// Rubik's Cube solver, v2 — a fresh two-phase search.
//
// One program, ten scrambled cubes, one 60 second wall. The solver is a
// Kociemba two-phase search written from scratch: every move table is
// derived from the 3D geometry of the cube (no copied tables), the pruning
// tables are built by breadth-first search at startup, and the search is
// budgeted by work (fixed node counts), never by the wall clock, so two
// runs on the same set write byte-identical answers.
//
// How it works, briefly:
//   * Phase 1 drives the cube into the subgroup G1 (corners and edges
//     oriented, the four middle-slice edges back in their slice) with an
//     IDA* search over all 18 moves, guided by two pruning tables
//     (corner-twist x slice, edge-flip x slice).
//   * Phase 2 finishes the cube inside G1 using only U, D and half turns
//     of the side faces, guided by two more tables (corner permutation x
//     middle-slice permutation, upper/lower edge permutation x
//     middle-slice permutation).
//   * Each cube is tried from three orientations (a different pair of
//     opposite faces as the phase-1 axis), many phase-1 routes are probed,
//     and the leftover node budget is spent improving the weakest cubes.
//     A reserve budget guarantees an answer for every cube.

import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- tuning
// All search budgets are node counts, so the run is deterministic: the
// same input always costs the same work and writes the same bytes.
const TOTAL_NODES = 1_000_000_000; // whole run, all ten cubes
const PASS1_PER_CUBE = 40_000_000; // first pass, per cube (2 runs)
const PASS1_RUN = 20_000_000; // nodes for one pass-1 run
const IMPROVE_CHUNK = 100_000_000; // nodes per improvement round (one deep run)
const IMPROVE_RUN = 100_000_000; // nodes for one improvement run
const RESERVE_NODES = 5_000_000; // kept back so no cube is left unsolved
const FIRST_MAX_TOTAL = 24; // longest total length accepted at first
const ABORT = 2;
const FOUND = 1;

// ---------------------------------------------------------------- geometry
type V3 = [number, number, number];
const V = (x: number, y: number, z: number): V3 => [x, y, z];
const dot = (a: V3, b: V3): number => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a: V3, b: V3): V3 => [
  a[1] * b[2] - a[2] * b[1],
  a[2] * b[0] - a[0] * b[2],
  a[0] * b[1] - a[1] * b[0],
];
const key3 = (a: V3): string => a[0] + ',' + a[1] + ',' + a[2];
const norm3 = (a: V3): V3 => {
  const l = Math.sqrt(dot(a, a));
  return [a[0] / l, a[1] / l, a[2] / l];
};
// Quarter-turn rotations about each axis, right-hand rule.
const rotX90 = (a: V3): V3 => [a[0], -a[2], a[1]];
const rotX_90 = (a: V3): V3 => [a[0], a[2], -a[1]];
const rotY90 = (a: V3): V3 => [a[2], a[1], -a[0]];
const rotY_90 = (a: V3): V3 => [-a[2], a[1], a[0]];
const rotZ90 = (a: V3): V3 => [-a[1], a[0], a[2]];
const rotZ_90 = (a: V3): V3 => [a[1], -a[0], a[2]];
type Rot = (a: V3) => V3;

// Faces in the string's order: U R F D L B. For each face: its outward
// normal, the direction its rows run towards (row 0 side), and the
// direction its columns run towards. This fixes the 54-letter facelet
// string layout.
const FACE_N: V3[] = [V(0, 1, 0), V(1, 0, 0), V(0, 0, 1), V(0, -1, 0), V(-1, 0, 0), V(0, 0, -1)];
const FACE_U: V3[] = [V(0, 0, -1), V(0, 1, 0), V(0, 1, 0), V(0, 0, 1), V(0, 1, 0), V(0, 1, 0)];
const FACE_R: V3[] = [V(1, 0, 0), V(0, 0, -1), V(1, 0, 0), V(1, 0, 0), V(0, 0, 1), V(-1, 0, 0)];
// The same six faces in move order (U D R L F B), for turning the cube.
const MV_FACE_N: V3[] = [V(0, 1, 0), V(0, -1, 0), V(1, 0, 0), V(-1, 0, 0), V(0, 0, 1), V(0, 0, -1)];

// Cubie slots, in the usual order: corners URF UFL ULB UBR DFR DLF DBL DRB,
// edges UR UF UL UB DR DF DL DB FR FL BL BR. Coordinates: x right, y up,
// z towards the front face.
const CORNER_POS: V3[] = [
  V(1, 1, 1), V(-1, 1, 1), V(-1, 1, -1), V(1, 1, -1),
  V(1, -1, 1), V(-1, -1, 1), V(-1, -1, -1), V(1, -1, -1),
];
const EDGE_POS: V3[] = [
  V(1, 1, 0), V(0, 1, 1), V(-1, 1, 0), V(0, 1, -1),
  V(1, -1, 0), V(0, -1, 1), V(-1, -1, 0), V(0, -1, -1),
  V(1, 0, 1), V(-1, 0, 1), V(-1, 0, -1), V(1, 0, -1),
];
const CORNER_SLOT = new Map<string, number>();
const EDGE_SLOT = new Map<string, number>();
for (let i = 0; i < 8; i++) CORNER_SLOT.set(key3(CORNER_POS[i]), i);
for (let i = 0; i < 12; i++) EDGE_SLOT.set(key3(EDGE_POS[i]), i);

// The three faces around a corner slot, in clockwise order as seen from
// outside the corner, with the up/down face first. A corner's twist is the
// index of the face its up/down sticker sits on.
function cornerCycle(pos: V3): V3[] {
  const faces: V3[] = [];
  for (let a = 0; a < 3; a++) {
    if (pos[a] !== 0) {
      const f: V3 = [0, 0, 0];
      f[a] = Math.sign(pos[a]);
      faces.push(f);
    }
  }
  const vn = norm3(pos);
  const e1 = norm3(cross(vn, V(0, 1, 0)));
  const e2 = cross(vn, e1);
  const ang = (f: V3): number => Math.atan2(dot(f, e2), dot(f, e1));
  faces.sort((a, b) => ang(b) - ang(a)); // clockwise seen from outside
  const yi = faces.findIndex((f) => f[1] !== 0);
  return faces.slice(yi).concat(faces.slice(0, yi));
}
const CORNER_CYCLE: V3[][] = CORNER_POS.map(cornerCycle);
function cycleIndex(slot: number, n: V3): number {
  const c = CORNER_CYCLE[slot];
  for (let i = 0; i < 3; i++) if (c[i][0] === n[0] && c[i][1] === n[1] && c[i][2] === n[2]) return i;
  return -1;
}

// For an edge, the "primary" sticker is its up/down one if it has one,
// else its front/back one.
function edgePrimarySolved(e: number): V3 {
  const p = EDGE_POS[e];
  if (p[1] !== 0) return V(0, Math.sign(p[1]), 0);
  return V(0, 0, Math.sign(p[2]));
}
function cornerPrimarySolved(c: number): V3 {
  return V(0, Math.sign(CORNER_POS[c][1]), 0);
}
// Edge orientation, Kociemba's definition: each edge slot has one
// designated "orientation" facelet — the U/D facelet for the eight U/D
// slots, the F/B facelet for the four middle-slice slots. An edge is
// oriented when its primary sticker sits on that facelet. ORI_N[s] is
// that facelet's normal; OTHER_N[s] is the slot's other facelet normal.
const ORI_N: V3[] = [
  V(0, 1, 0), V(0, 1, 0), V(0, 1, 0), V(0, 1, 0),
  V(0, -1, 0), V(0, -1, 0), V(0, -1, 0), V(0, -1, 0),
  V(0, 0, 1), V(0, 0, 1), V(0, 0, -1), V(0, 0, -1),
];
const OTHER_N: V3[] = EDGE_POS.map((p, s) => {
  const faces: V3[] = [];
  for (let a = 0; a < 3; a++) {
    if (p[a] !== 0) {
      const f: V3 = [0, 0, 0];
      f[a] = Math.sign(p[a]);
      faces.push(f);
    }
  }
  return faces.find((f) => !(f[0] === ORI_N[s][0] && f[1] === ORI_N[s][1] && f[2] === ORI_N[s][2])) as V3;
});
function edgeOriented(np: V3, slot: number): number {
  return np[0] === ORI_N[slot][0] && np[1] === ORI_N[slot][1] && np[2] === ORI_N[slot][2] ? 0 : 1;
}

// Facelet bookkeeping: which facelet indices sit on each cubie slot.
const FACELET_POS: V3[] = [];
const FACELET_N: V3[] = [];
for (let f = 0; f < 6; f++) {
  for (let r = 0; r < 3; r++) {
    for (let c = 0; c < 3; c++) {
      const p: V3 = [
        FACE_N[f][0] + FACE_U[f][0] * (1 - r) + FACE_R[f][0] * (c - 1),
        FACE_N[f][1] + FACE_U[f][1] * (1 - r) + FACE_R[f][1] * (c - 1),
        FACE_N[f][2] + FACE_U[f][2] * (1 - r) + FACE_R[f][2] * (c - 1),
      ];
      FACELET_POS.push(p);
      FACELET_N.push(FACE_N[f]);
    }
  }
}
const CORNER_FACELETS: number[][] = CORNER_POS.map((p) => {
  const out: number[] = [];
  for (let i = 0; i < 54; i++) if (key3(FACELET_POS[i]) === key3(p)) out.push(i);
  return out;
});
const EDGE_FACELETS: number[][] = EDGE_POS.map((p) => {
  const out: number[] = [];
  for (let i = 0; i < 54; i++) if (key3(FACELET_POS[i]) === key3(p)) out.push(i);
  return out;
});
// Colour sets of each cubie in the solved state, for identifying a cubie
// from the colours on a slot.
function faceOfNormal(n: V3): string {
  if (n[0] === 1) return 'R';
  if (n[0] === -1) return 'L';
  if (n[1] === 1) return 'U';
  if (n[1] === -1) return 'D';
  if (n[2] === 1) return 'F';
  return 'B';
}
const CORNER_COLOURS = new Map<string, number>();
const EDGE_COLOURS = new Map<string, number>();
for (let c = 0; c < 8; c++) {
  const cols = CORNER_FACELETS[c].map((i) => faceOfNormal(FACELET_N[i])).sort().join('');
  CORNER_COLOURS.set(cols, c);
}
for (let e = 0; e < 12; e++) {
  const cols = EDGE_FACELETS[e].map((i) => faceOfNormal(FACELET_N[i])).sort().join('');
  EDGE_COLOURS.set(cols, e);
}

// ---------------------------------------------------------------- cubies
interface Cubies {
  cp: number[];
  co: number[];
  ep: number[];
  eo: number[];
}
function solvedCubies(): Cubies {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function parseCube(str: string): Cubies {
  if (str.length !== 54) throw new Error('cube string is not 54 letters');
  const cp = new Array<number>(8);
  const co = new Array<number>(8);
  const ep = new Array<number>(12);
  const eo = new Array<number>(12);
  for (let s = 0; s < 8; s++) {
    const fl = CORNER_FACELETS[s];
    const cols = [str[fl[0]], str[fl[1]], str[fl[2]]];
    const key = cols.slice().sort().join('');
    const c = CORNER_COLOURS.get(key);
    if (c === undefined) throw new Error('no corner matches ' + key);
    cp[s] = c;
    const prim = faceOfNormal(cornerPrimarySolved(c)); // 'U' or 'D'
    const at = cols.indexOf(prim);
    co[s] = cycleIndex(s, FACELET_N[fl[at]]);
  }
  for (let s = 0; s < 12; s++) {
    const fl = EDGE_FACELETS[s];
    const cols = [str[fl[0]], str[fl[1]]];
    const key = cols.slice().sort().join('');
    const e = EDGE_COLOURS.get(key);
    if (e === undefined) throw new Error('no edge matches ' + key);
    ep[s] = e;
    const prim = faceOfNormal(edgePrimarySolved(e));
    const at = cols.indexOf(prim);
    eo[s] = edgeOriented(FACELET_N[fl[at]], s);
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------- moves
// Move m = face * 3 + power, face order U D R L F B, power 0 = clockwise,
// 1 = half, 2 = counter-clockwise.
const MOVE_NAME = [
  'U', 'U2', "U'", 'D', 'D2', "D'",
  'R', 'R2', "R'", 'L', 'L2', "L'",
  'F', 'F2', "F'", 'B', 'B2', "B'",
];
const OPP = [1, 0, 3, 2, 5, 4];
const P2_MOVES = [0, 1, 2, 3, 4, 5, 7, 10, 13, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const FACE_ROT: Rot[] = [rotY_90, rotY90, rotX_90, rotX90, rotZ_90, rotZ90];
const FACE_AXIS = [1, 1, 0, 0, 2, 2];
const FACE_LAYER = [1, -1, 1, -1, 1, -1];

// Derive a move's cubie permutation and orientation deltas from the
// geometry: turn the solved cube's layer and read off where every cubie
// lands and which way its primary sticker points.
function deriveMove(m: number): { cpPerm: number[]; coDelta: number[]; epPerm: number[]; eoDelta: number[] } {
  const f = (m / 3) | 0;
  const pow = (m % 3) + 1;
  const rot = FACE_ROT[f];
  const axis = FACE_AXIS[f];
  const layer = FACE_LAYER[f];
  let cp = [0, 1, 2, 3, 4, 5, 6, 7];
  let cpn: V3[] = [0, 1, 2, 3, 4, 5, 6, 7].map((c) => cornerPrimarySolved(c));
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let epn: V3[] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map((e) => edgePrimarySolved(e));
  for (let k = 0; k < pow; k++) {
    const ncp = cp.slice();
    const ncpn = cpn.slice();
    const nep = ep.slice();
    const nepn = epn.slice();
    for (let s = 0; s < 8; s++) {
      const p = CORNER_POS[s];
      if (p[axis] === layer) {
        const s2 = CORNER_SLOT.get(key3(rot(p))) as number;
        ncp[s2] = cp[s];
        ncpn[s2] = rot(cpn[s]);
      }
    }
    for (let s = 0; s < 12; s++) {
      const p = EDGE_POS[s];
      if (p[axis] === layer) {
        const s2 = EDGE_SLOT.get(key3(rot(p))) as number;
        nep[s2] = ep[s];
        nepn[s2] = rot(epn[s]);
      }
    }
    cp = ncp;
    cpn = ncpn;
    ep = nep;
    epn = nepn;
  }
  const cpPerm = cp.slice();
  const coDelta = cpn.map((np, i) => cycleIndex(i, np));
  const epPerm = ep.slice();
  const eoDelta = epn.map((np, i) => edgeOriented(np, i));
  return { cpPerm, coDelta, epPerm, eoDelta };
}
const CP_PERM: number[][] = [];
const CO_DELTA: number[][] = [];
const EP_PERM: number[][] = [];
const EO_DELTA: number[][] = [];
const CP_SLOT: number[][] = []; // inverse: where the cubie on a slot goes
const EP_SLOT: number[][] = [];
for (let m = 0; m < 18; m++) {
  const d = deriveMove(m);
  CP_PERM.push(d.cpPerm);
  CO_DELTA.push(d.coDelta);
  EP_PERM.push(d.epPerm);
  EO_DELTA.push(d.eoDelta);
  const cs = new Array<number>(8);
  const es = new Array<number>(12);
  for (let i = 0; i < 8; i++) cs[d.cpPerm[i]] = i;
  for (let i = 0; i < 12; i++) es[d.epPerm[i]] = i;
  CP_SLOT.push(cs);
  EP_SLOT.push(es);
}

// Apply a move sequence to a cubie state with the derived tables.
function applyMovesToCubies(st: Cubies, moves: number[]): Cubies {
  let cp = st.cp.slice();
  let co = st.co.slice();
  let ep = st.ep.slice();
  let eo = st.eo.slice();
  for (const m of moves) {
    const cpp = CP_PERM[m];
    const cod = CO_DELTA[m];
    const epp = EP_PERM[m];
    const eod = EO_DELTA[m];
    const ncp = new Array<number>(8);
    const nco = new Array<number>(8);
    const nep = new Array<number>(12);
    const neo = new Array<number>(12);
    for (let i = 0; i < 8; i++) {
      ncp[i] = cp[cpp[i]];
      nco[i] = (co[cpp[i]] + cod[i]) % 3;
    }
    for (let i = 0; i < 12; i++) {
      nep[i] = ep[epp[i]];
      neo[i] = (eo[epp[i]] + eod[i]) % 2;
    }
    cp = ncp;
    co = nco;
    ep = nep;
    eo = neo;
  }
  return { cp, co, ep, eo };
}
function invertCubies(st: Cubies): Cubies {
  const cp = new Array<number>(8);
  const co = new Array<number>(8);
  const ep = new Array<number>(12);
  const eo = new Array<number>(12);
  for (let i = 0; i < 8; i++) {
    cp[st.cp[i]] = i;
    co[st.cp[i]] = (3 - st.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[st.ep[i]] = i;
    eo[st.ep[i]] = st.eo[i];
  }
  return { cp, co, ep, eo };
}
function invertMoves(moves: number[]): number[] {
  const out: number[] = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i];
    const pow = m % 3;
    out.push(m - pow + (pow === 0 ? 2 : pow === 2 ? 0 : 1));
  }
  return out;
}

// Rotate a whole cube state (used to try a different phase-1 axis): every
// cubie turns with the rotation, and its orientation is re-read from where
// its primary sticker points.
function rotateState(st: Cubies, rot: Rot): Cubies {
  const cp = new Array<number>(8);
  const co = new Array<number>(8);
  const ep = new Array<number>(12);
  const eo = new Array<number>(12);
  for (let s = 0; s < 8; s++) {
    const s2 = CORNER_SLOT.get(key3(rot(CORNER_POS[s]))) as number;
    cp[s2] = st.cp[s];
    co[s2] = cycleIndex(s2, rot(CORNER_CYCLE[s][st.co[s]]));
  }
  for (let s = 0; s < 12; s++) {
    const s2 = EDGE_SLOT.get(key3(rot(EDGE_POS[s]))) as number;
    ep[s2] = st.ep[s];
    // The primary sticker's normal now: if the edge was oriented it sat on
    // the slot's orientation facelet, else on the slot's other face.
    const np = rot(st.eo[s] === 0 ? ORI_N[s] : OTHER_N[s]);
    eo[s2] = edgeOriented(np, s2);
  }
  return { cp, co, ep, eo };
}
const AXIS_ROTS: Rot[] = [(a: V3): V3 => a, rotZ90, rotX_90];
// For each axis, which original face a move in the turned frame means.
const AXIS_FACE_MAP: number[][] = AXIS_ROTS.map((rot) => {
  const map = new Array<number>(6);
  for (let fp = 0; fp < 6; fp++) {
    for (let f = 0; f < 6; f++) {
      const r = rot(MV_FACE_N[f]);
      if (r[0] === MV_FACE_N[fp][0] && r[1] === MV_FACE_N[fp][1] && r[2] === MV_FACE_N[fp][2]) map[fp] = f;
    }
  }
  return map;
});
function conjugateMove(m: number, ax: number): number {
  const f = (m / 3) | 0;
  const pow = m % 3;
  return AXIS_FACE_MAP[ax][f] * 3 + pow;
}

// ---------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function permToIndex(p: number[]): number {
  let idx = 0;
  const n = p.length;
  const used = new Array<boolean>(n).fill(false);
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = 0; j < p[i]; j++) if (!used[j]) c++;
    idx += c * FACT[n - 1 - i];
    used[p[i]] = true;
  }
  return idx;
}
function indexToPerm(idx: number, n: number): number[] {
  const avail: number[] = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array<number>(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    p[i] = avail.splice(q, 1)[0];
  }
  return p;
}
function cnk(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return Math.round(r);
}
function twistToOri(t: number): number[] {
  const co = new Array<number>(8).fill(0);
  let s = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = t % 3;
    s += co[i];
    t = (t / 3) | 0;
  }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
function oriToTwist(co: number[]): number {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function flipToOri(f: number): number[] {
  const eo = new Array<number>(12).fill(0);
  let s = 0;
  for (let i = 0; i < 11; i++) {
    eo[i] = f % 2;
    s += eo[i];
    f = (f / 2) | 0;
  }
  eo[11] = (2 - (s % 2)) % 2;
  return eo;
}
function oriToFlip(eo: number[]): number {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
// Middle-slice coordinate: the four slots holding middle-slice edges. The
// solved combination {8,9,10,11} is the largest in colex order (rank 494),
// so the coordinate is 494 minus the colex rank — the solved state is 0,
// which is what the phase-1 goal test and the pruning tables expect.
function slotsToSlice(ch: number[]): number {
  return 494 - (cnk(ch[0], 1) + cnk(ch[1], 2) + cnk(ch[2], 3) + cnk(ch[3], 4));
}
function sliceToSlots(s: number): number[] {
  const ch: number[] = [];
  let rem = 494 - s;
  let max = 11;
  for (let k = 4; k >= 1; k--) {
    let c = max;
    while (cnk(c, k) > rem) c--;
    ch.unshift(c);
    rem -= cnk(c, k);
    max = c - 1;
  }
  return ch;
}
function coordsOf(st: Cubies): { tw: number; fl: number; sl: number } {
  const ch: number[] = [];
  for (let i = 0; i < 12; i++) if (st.ep[i] >= 8) ch.push(i);
  return { tw: oriToTwist(st.co), fl: oriToFlip(st.eo), sl: slotsToSlice(ch) };
}
function p2coords(st: Cubies): { cp: number; eud: number; ee: number } {
  return {
    cp: permToIndex(st.cp),
    eud: permToIndex(st.ep.slice(0, 8)),
    ee: permToIndex(st.ep.slice(8).map((x) => x - 8)),
  };
}

// ---------------------------------------------------------------- tables
let TWM = new Uint16Array(0);
let FLM = new Uint16Array(0);
let SLM = new Uint16Array(0);
let CPM2 = new Uint16Array(0);
let EUDM = new Uint16Array(0);
let EEM = new Uint8Array(0);
let P1A = new Int8Array(0);
let P1B = new Int8Array(0);
let P2A = new Int8Array(0);
let P2B = new Int8Array(0);

function buildMoveTables(): void {
  TWM = new Uint16Array(2187 * 18);
  FLM = new Uint16Array(2048 * 18);
  SLM = new Uint16Array(495 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = twistToOri(t);
    for (let m = 0; m < 18; m++) {
      const nco = new Array<number>(8);
      for (let i = 0; i < 8; i++) nco[i] = (co[CP_PERM[m][i]] + CO_DELTA[m][i]) % 3;
      TWM[t * 18 + m] = oriToTwist(nco);
    }
  }
  for (let f = 0; f < 2048; f++) {
    const eo = flipToOri(f);
    for (let m = 0; m < 18; m++) {
      const neo = new Array<number>(12);
      for (let i = 0; i < 12; i++) neo[i] = (eo[EP_PERM[m][i]] + EO_DELTA[m][i]) % 2;
      FLM[f * 18 + m] = oriToFlip(neo);
    }
  }
  for (let s = 0; s < 495; s++) {
    const ch = sliceToSlots(s);
    for (let m = 0; m < 18; m++) {
      const nch = ch.map((i) => EP_SLOT[m][i]).sort((a, b) => a - b);
      SLM[s * 18 + m] = slotsToSlice(nch);
    }
  }
  CPM2 = new Uint16Array(40320 * 10);
  EUDM = new Uint16Array(40320 * 10);
  EEM = new Uint8Array(24 * 10);
  for (let c = 0; c < 40320; c++) {
    const cp = indexToPerm(c, 8);
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const ncp = new Array<number>(8);
      for (let i = 0; i < 8; i++) ncp[i] = cp[CP_PERM[m][i]];
      CPM2[c * 10 + j] = permToIndex(ncp);
    }
  }
  for (let e = 0; e < 40320; e++) {
    const ep = indexToPerm(e, 8);
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const nep = new Array<number>(8);
      for (let i = 0; i < 8; i++) nep[i] = ep[EP_PERM[m][i]];
      EUDM[e * 10 + j] = permToIndex(nep);
    }
  }
  for (let e = 0; e < 24; e++) {
    const ep = indexToPerm(e, 4);
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const nep = new Array<number>(4);
      for (let i = 0; i < 4; i++) nep[i] = ep[EP_PERM[m][8 + i] - 8];
      EEM[e * 10 + j] = permToIndex(nep);
    }
  }
}

// Breadth-first pruning table over two coordinates at once.
function bfsPair(
  sizeA: number,
  sizeB: number,
  moveA: (a: number, mi: number) => number,
  moveB: (b: number, mi: number) => number,
  moves: number[],
): Int8Array {
  const size = sizeA * sizeB;
  const t = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let qh = 0;
  let qt = 0;
  t[0] = 0;
  q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++];
    const a = (s / sizeB) | 0;
    const b = s % sizeB;
    const d = t[s] + 1;
    for (let mi = 0; mi < moves.length; mi++) {
      const ns = moveA(a, mi) * sizeB + moveB(b, mi);
      if (t[ns] === -1) {
        t[ns] = d;
        q[qt++] = ns;
      }
    }
  }
  return t;
}
function buildPruneTables(): void {
  const all18: number[] = [];
  for (let m = 0; m < 18; m++) all18.push(m);
  const ten: number[] = [];
  for (let j = 0; j < 10; j++) ten.push(j);
  P1A = bfsPair(2187, 495, (tw, mi) => TWM[tw * 18 + all18[mi]], (sl, mi) => SLM[sl * 18 + all18[mi]], all18);
  P1B = bfsPair(2048, 495, (fl, mi) => FLM[fl * 18 + all18[mi]], (sl, mi) => SLM[sl * 18 + all18[mi]], all18);
  P2A = bfsPair(40320, 24, (cp, mi) => CPM2[cp * 10 + mi], (ee, mi) => EEM[ee * 10 + mi], ten);
  P2B = bfsPair(40320, 24, (eud, mi) => EUDM[eud * 10 + mi], (ee, mi) => EEM[ee * 10 + mi], ten);
}

// ---------------------------------------------------------------- search
// The search is Kociemba's two-phase, driven the way the kit's baseline
// drives it: phase 1 is an iterative-deepening DFS, and every phase-1 leaf
// (a cube in the subgroup) is immediately tried through phase 2, which
// itself deepens from its lower bound while the total can still beat the
// best solution so far. One global node budget is shared by everything, so
// time goes where it helps; the search never reads the clock.
const S = { used: 0, limit: 0, stop: false };

function d1bound(tw: number, fl: number, sl: number): number {
  const a = P1A[tw * 495 + sl];
  const b = P1B[fl * 495 + sl];
  return a > b ? a : b;
}
function d2bound(cp: number, eud: number, ee: number): number {
  const a = P2A[cp * 24 + ee];
  const b = P2B[eud * 24 + ee];
  return a > b ? a : b;
}

// Phase-2 depth-first search at one fixed depth. Returns FOUND, 0, ABORT.
function p2dfs(
  cp: number, eud: number, ee: number, rem: number, depth: number, lastFace: number,
  sols: number[][], path: Int32Array,
): number {
  if (++S.used > S.limit) {
    S.stop = true;
    return ABORT;
  }
  if (rem === 0) {
    if (cp === 0 && eud === 0 && ee === 0) {
      sols.push(Array.from(path.slice(0, depth)));
      return FOUND;
    }
    return 0;
  }
  if (d2bound(cp, eud, ee) > rem) return 0;
  for (let j = 0; j < 10; j++) {
    const m = P2_MOVES[j];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (OPP[f] === lastFace && f < lastFace) continue;
    path[depth] = m;
    const r = p2dfs(CPM2[cp * 10 + j], EUDM[eud * 10 + j], EEM[ee * 10 + j], rem - 1, depth + 1, f, sols, path);
    if (r === ABORT) return ABORT;
    if (r === FOUND) return FOUND;
  }
  return 0;
}

// Phase 2 for one subgroup state: deepen from the lower bound while the
// total can still beat `cap`. Returns the phase-2 moves or null.
function phase2(cp: number, eud: number, ee: number, d1: number, cap: number): number[] | null {
  const d2min = d2bound(cp, eud, ee);
  for (let d2 = d2min; d1 + d2 <= cap; d2++) {
    const sols: number[][] = [];
    const path = new Int32Array(24);
    const r = p2dfs(cp, eud, ee, d2, 0, -1, sols, path);
    if (r === FOUND) return sols[0];
    if (r === ABORT) return null;
  }
  return null;
}

interface Best {
  moves: number[] | null;
}

// A phase-1 solution whose last move is itself a subgroup move is skipped:
// the same total is reachable with that move counted in phase 2 instead,
// so probing it would only repeat work.
const IN_P2 = new Uint8Array(18);
for (const m of P2_MOVES) IN_P2[m] = 1;

// Phase-1 depth-first search. At each subgroup leaf, phase 2 is tried at
// once and `best` is updated when a shorter total turns up.
function p1dfs(
  tw: number, fl: number, sl: number, rem: number, depth: number, lastFace: number,
  d1: number, root: Cubies, best: Best, cap: number, path: Int32Array,
): void {
  if (++S.used > S.limit) {
    S.stop = true;
    return;
  }
  if (rem === 0) {
    if (tw === 0 && fl === 0 && sl === 0) {
      if (depth > 0 && IN_P2[path[depth - 1]]) return;
      const p1 = Array.from(path.slice(0, depth));
      const g1 = applyMovesToCubies(root, p1);
      const { cp, eud, ee } = p2coords(g1);
      const limit = best.moves ? best.moves.length - 1 : cap;
      if (d1 + d2bound(cp, eud, ee) > limit) return;
      const p2 = phase2(cp, eud, ee, d1, limit);
      if (p2) {
        const tot = p1.concat(p2);
        if (!best.moves || tot.length < best.moves.length) best.moves = tot;
      }
    }
    return;
  }
  if (d1bound(tw, fl, sl) > rem) return;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (OPP[f] === lastFace && f < lastFace) continue;
    path[depth] = m;
    p1dfs(TWM[tw * 18 + m], FLM[fl * 18 + m], SLM[sl * 18 + m], rem - 1, depth + 1, f, d1, root, best, cap, path);
    if (S.stop) return;
  }
}

// One axis, interleaved: deepen phase 1 from its lower bound; every leaf
// is tried through phase 2. `cap` is the longest total accepted. The
// search stops when the node budget is spent or no shorter total is
// possible at this axis.
function solveAxis(rs: Cubies, cap: number, best: Best): void {
  const { tw, fl, sl } = coordsOf(rs);
  const h0 = d1bound(tw, fl, sl);
  const path = new Int32Array(16);
  for (let d1 = h0; d1 <= cap; d1++) {
    if (best.moves && d1 >= best.moves.length) break;
    p1dfs(tw, fl, sl, d1, 0, -1, d1, rs, best, cap, path);
    if (S.stop) return;
  }
}

interface CubeWork {
  id: string;
  st: Cubies;
  best: number[] | null;
  nextRun: number;
}

// One axis run: a (possibly turned, possibly inverted) cube state plus how
// to map a solution for it back to a solution for the original cube.
interface Run {
  st: Cubies;
  unmap: (m: number[]) => number[];
}

// All six runs for a cube, best first: the inverse on the U/D axis, then
// the cube itself on U/D, then the inverse and the cube on the other two
// axes. The inverse is often shorter, and the U/D axis is the primary one.
function allRuns(w: CubeWork): Run[] {
  const inv = invertCubies(w.st);
  const runs: Run[] = [];
  // Interleave inverse and forward per axis so each axis is tried both ways
  // before moving on: inverse-U/D, forward-U/D, inverse-R/L, ...
  for (let ax = 0; ax < 3; ax++) {
    const rsI = ax === 0 ? inv : rotateState(inv, AXIS_ROTS[ax]);
    const rsF = ax === 0 ? w.st : rotateState(w.st, AXIS_ROTS[ax]);
    const conj = ax === 0 ? (res: number[]): number[] => res : (res: number[]): number[] => res.map((m) => conjugateMove(m, ax));
    runs.push({ st: rsI, unmap: (res) => invertMoves(conj(res)) });
    runs.push({ st: rsF, unmap: conj });
  }
  return runs;
}

// One cube, up to `chunk` fresh nodes over the given runs (each run gets
// at most `perRun` nodes). Short solutions need deep single runs, so a
// run is given a large budget rather than splitting the chunk thinly
// across all of them. `cap` is the longest total accepted. `startAt`
// rotates which run goes first, so repeated rounds cover every run.
function solveCube(w: CubeWork, cap: number, chunk: number, runs: Run[], perRun: number, startAt: number): number {
  const deadline = Math.min(S.used + chunk, TOTAL_NODES);
  const best: Best = { moves: w.best };
  let tried = 0;
  for (let k = 0; k < runs.length; k++) {
    if (S.used >= deadline) break;
    if (best.moves && best.moves.length <= 16) break;
    const run = runs[(startAt + k) % runs.length];
    const axisBest: Best = { moves: null };
    const axisCap = Math.min(cap, best.moves ? best.moves.length - 1 : cap);
    S.limit = Math.min(S.used + perRun, deadline);
    S.stop = false;
    solveAxis(run.st, axisCap, axisBest);
    tried++;
    if (axisBest.moves) {
      const mapped = run.unmap(axisBest.moves);
      if (!best.moves || mapped.length < best.moves.length) best.moves = mapped;
    }
  }
  w.best = best.moves;
  return tried;
}

function solveAll(cubes: CubeWork[]): void {
  const pass1End = TOTAL_NODES - RESERVE_NODES;
  const runLists = new Map<CubeWork, Run[]>();
  for (const w of cubes) runLists.set(w, allRuns(w));
  // Pass 1: every cube gets its U/D axis both ways (inverse first), 25M
  // nodes a run. That establishes a solid solution for every cube.
  for (const w of cubes) {
    if (S.used >= pass1End) break;
    const runs = runLists.get(w) as Run[];
    const chunk = Math.min(PASS1_PER_CUBE, pass1End - S.used);
    solveCube(w, FIRST_MAX_TOTAL, chunk, runs.slice(0, 2), PASS1_RUN, 0);
  }
  // Improvement: spend what is left round-robin over the cubes that can
  // still improve, one deep run at a time, rotating through the runs so
  // every axis and the inverse get a turn. Round-robin, not worst-first:
  // a short solution that drops one more move is worth more points than
  // a long one dropping one, so every cube deserves its turn.
  let nextCube = 0;
  for (;;) {
    if (S.used >= pass1End) break;
    let target: CubeWork | null = null;
    for (let k = 0; k < cubes.length; k++) {
      const w = cubes[(nextCube + k) % cubes.length];
      if (!w.best || w.best.length > 16) {
        target = w;
        nextCube = (nextCube + k + 1) % cubes.length;
        break;
      }
    }
    if (!target) break;
    const chunk = Math.min(IMPROVE_CHUNK, pass1End - S.used);
    const cap = target.best ? target.best.length - 1 : FIRST_MAX_TOTAL;
    const runs = runLists.get(target) as Run[];
    const tried = solveCube(target, cap, chunk, runs, IMPROVE_RUN, target.nextRun);
    target.nextRun = (target.nextRun + tried) % runs.length;
  }
  // Rescue: no cube is left without a solution file.
  for (const w of cubes) {
    if (w.best) continue;
    const runs = runLists.get(w) as Run[];
    solveCube(w, 30, RESERVE_NODES, runs.slice(0, 2), RESERVE_NODES, 0);
    if (!w.best) solveCube(w, 40, RESERVE_NODES, runs.slice(0, 2), RESERVE_NODES, 0);
  }
}
// ---------------------------------------------------------------- main
// Safety net: never write a solution that does not solve its cube. The
// search only accepts routes that reach the solved state, so this should
// never fire — but a wrong solution and a missing one both score 0, and
// a verified one is guaranteed correct.
function solvesCube(st: Cubies, moves: number[]): boolean {
  const end = applyMovesToCubies(st, moves);
  for (let i = 0; i < 8; i++) if (end.cp[i] !== i || end.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (end.ep[i] !== i || end.eo[i] !== 0) return false;
  return true;
}

function main(): void {
  buildMoveTables();
  buildPruneTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const cubes: CubeWork[] = [];
  for (const id of ids) {
    const str = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    cubes.push({ id, st: parseCube(str), best: null, nextRun: 0 });
  }
  solveAll(cubes);
  for (const w of cubes) {
    mkdirSync(join(O, w.id), { recursive: true });
    const ok = w.best !== null && solvesCube(w.st, w.best);
    const text = ok ? (w.best as number[]).map((m) => MOVE_NAME[m]).join(' ') : '';
    writeFileSync(join(O, w.id, 'solution.txt'), text + '\n');
  }
}

export {
  parseCube,
  solvedCubies,
  applyMovesToCubies,
  deriveMove,
  rotateState,
  invertCubies,
  invertMoves,
  coordsOf,
  p2coords,
  slotsToSlice,
  sliceToSlots,
  buildMoveTables,
  buildPruneTables,
  CP_PERM,
  CO_DELTA,
  EP_PERM,
  EO_DELTA,
  MOVE_NAME,
};

if (process.argv[1] && process.argv[1].endsWith('main.ts')) main();
