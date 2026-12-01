[![Competition](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/gboy60134-ai/rubiks-cube-solver-20261129-v2/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/gboy60134-ai/rubiks-cube-solver-20261129-v2/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)

# Rubik's Cube Solver v2

A genuine Kociemba two-phase solver for the
[Rubik's Cube solver bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129):
one Node 22 program (`main.ts`, stdlib only) that solves 10 scrambled
3×3×3 cubes in a single 60-second run.

## How it works

Every move table is derived from the 3D geometry of the cube — no copied
tables. The solver:

- **Phase 1** drives the cube into the subgroup G1 (corners and edges
  oriented, the four middle-slice edges back in their slice) with an IDA*
  search over all 18 moves, guided by two pruning tables built by
  breadth-first search (corner-twist × slice, edge-flip × slice).
- **Phase 2** finishes the cube inside G1 using only U, D and half turns
  of the side faces, guided by two more tables (corner permutation ×
  middle-slice permutation, upper/lower edge permutation ×
  middle-slice permutation).
- Each cube is tried from **three orientations** (a different pair of
  opposite faces as the phase-1 axis) and as its **inverse cube** (whose
  short routes invert into short routes for the original) — the inverse
  is often shorter.
- The search is **budgeted by work** (fixed node counts, 1 billion nodes
  for the whole set), never by the wall clock, so two runs on the same
  set write byte-identical answers. A reserve budget guarantees an
  answer for every cube, and every solution is verified to solve its
  cube before it is written.

## Practice result

| instance | moves | points |
|----------|-------|--------|
| i001 | 16 | 812,500 |
| i002 | 17 | 822,837 |
| i003 | 18 | 683,951 |
| i004 | 20 | 592,000 |
| i005 | 19 | 767,313 |
| i006 | 16 | 812,500 |
| i007 | 20 | 592,000 |
| i008 | 19 | 698,615 |
| i009 | 20 | 712,000 |
| i010 | 20 | 650,000 |

**Practice score: 714,372** (house two-phase baseline: 564,967).
All 10 instances answered; two runs byte-identical.

## Run it

```sh
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

It reads `<input>/<id>/cube.txt` (54-letter facelet strings) and writes
`<output>/<id>/solution.txt` (moves separated by whitespace).

---

Built with [make.fun](https://make.fun/r/ba64hgf4) — enter the bounty and
claim rewards in USDC on Solana.
