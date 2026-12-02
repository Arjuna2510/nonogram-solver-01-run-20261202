# Nonogram Solver

Exact nonogram solver for make.fun competition `nonogram-solver-01-run-20261202`.
Reads each `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`
(one line per row, `#` filled, `.` empty).

## Algorithm

1. **Exact line solving** — for each row/column, a forward/backward DP over
   block placements computes which cells are filled in *every* consistent
   placement and which are empty in *every* one; cells fixed by all
   placements are written.
2. **Constraint propagation** — line solving is repeated over rows and
   columns with dirty-line tracking until a fixed point. Only lines through
   a changed cell are re-solved, so a search node's propagation is cheap.
3. **Probing with consensus** — for each unknown cell, both values are tried
   with propagation; a value that contradicts fixes the cell to the other
   value (keeping the whole successful trial's grid), and when neither
   contradicts, the cells both trials agree on are forced anyway. Rounds
   repeat until a full pass moves nothing. This is what cracks dense random
   puzzles, where plain line solving fixes almost nothing.
4. **Depth-first search** — when probing stalls, branch on a whole line's
   placements when a line has few of them (each branch fixes an entire
   line), falling back to branching on an unknown cell of the row/column
   with the fewest unknowns (filled tried first).

Deterministic: the search is budgeted by work counts (line solves /
search nodes), never by the wall clock, so two runs write identical bytes.
If a puzzle exhausts its budget unsolved, the best partial grid found so
far is written (unknowns as `.`), so every instance stays answered in
format.

## Run locally

```sh
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=/tmp/nonogram-out node main.ts
```

No dependencies, no network. Node 22+ (type-stripping, erasable syntax only).
