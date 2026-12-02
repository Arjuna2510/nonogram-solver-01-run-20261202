// Nonogram solver — exact line solving by DP (forward/backward reachability
// over block placements, intersected to fix cells) + constraint propagation
// to a fixed point + depth-first search branching on the most-constrained
// unknown cell. No network, no dependencies, no clock reads: the search is
// budgeted by work counts (line solves / search nodes), never by the wall
// clock, so two runs write identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budgets (deterministic). A puzzle that exhausts its budget still
// writes a valid solution.txt from its best partial grid (unknowns as '.').
let LINE_SOLVES_TOTAL = 0;
const MAX_LINE_SOLVES_TOTAL = 5000000;
const MAX_LINE_SOLVES_PER_PUZZLE = 1000000;
const MAX_NODES_PER_PUZZLE = 5000;
const MAX_PROBES_PER_PUZZLE = 40000;

// ---------- line solver ----------
// solveLine(clue, line, n): exact line solve. Mutates `line` in place.
// Returns 0 = contradiction, 1 = unchanged, 2 = changed.
let Fbuf = new Uint8Array(0);
let Bbuf = new Uint8Array(0);
let diffArr = new Int32Array(0);
let zPref = new Int32Array(0);

function ensureScratch(k, n) {
  const need = (k + 1) * (n + 1);
  if (Fbuf.length < need) {
    Fbuf = new Uint8Array(need);
    Bbuf = new Uint8Array(need);
  }
  if (diffArr.length < n + 1) diffArr = new Int32Array(n + 1);
  if (zPref.length < n + 1) zPref = new Int32Array(n + 1);
}

function solveLine(clue, line, n) {
  const k = clue.length;
  LINE_SOLVES_TOTAL++;
  if (k === 0) {
    let changed = false;
    for (let j = 0; j < n; j++) {
      if (line[j] === 1) return 0;
      if (line[j] === -1) {
        line[j] = 0;
        changed = true;
      }
    }
    return changed ? 2 : 1;
  }
  ensureScratch(k, n);
  const stride = n + 1;
  const F = Fbuf;
  const B = Bbuf;
  // zPref[j] = number of cells in [0, j) that cannot be filled (known empty).
  zPref[0] = 0;
  for (let j = 0; j < n; j++) zPref[j + 1] = zPref[j] + (line[j] === 0 ? 1 : 0);
  // F[i][j]: first i blocks fit inside the prefix [0, j).
  F[0] = 1;
  for (let j = 1; j <= n; j++) F[j] = F[j - 1] && line[j - 1] !== 1 ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const c = clue[i - 1];
    const base = i * stride;
    F[base] = 0;
    for (let j = 1; j <= n; j++) {
      let v = 0;
      if (line[j - 1] !== 1 && F[base + j - 1]) {
        v = 1; // cell j-1 empty
      } else if (j >= c && zPref[j] - zPref[j - c] === 0) {
        // block i-1 occupies [j-c, j)
        if (j - c === 0) {
          if (i - 1 === 0) v = 1;
        } else if (line[j - c - 1] !== 1 && F[(i - 1) * stride + (j - c - 1)]) {
          v = 1;
        }
      }
      F[base + j] = v;
    }
  }
  if (!F[k * stride + n]) return 0;
  // B[i][j]: blocks i..k-1 fit inside the suffix [j, n).
  const kb = k * stride;
  B[kb + n] = 1;
  for (let j = n - 1; j >= 0; j--) B[kb + j] = B[kb + j + 1] && line[j] !== 1 ? 1 : 0;
  for (let i = k - 1; i >= 0; i--) {
    const c = clue[i];
    const base = i * stride;
    B[base + n] = 0;
    for (let j = n - 1; j >= 0; j--) {
      let v = 0;
      if (line[j] !== 1 && B[base + j + 1]) {
        v = 1; // cell j empty
      } else if (j + c <= n && zPref[j + c] - zPref[j] === 0) {
        // block i starts at j
        if (j + c === n) {
          if (i + 1 === k) v = 1;
        } else if (line[j + c] !== 1 && B[(i + 1) * stride + j + c + 1]) {
          v = 1;
        }
      }
      B[base + j] = v;
    }
  }
  // Cells possibly filled: mark every block placement consistent with F/B.
  for (let j = 0; j <= n; j++) diffArr[j] = 0;
  for (let i = 0; i < k; i++) {
    const c = clue[i];
    const bbase = (i + 1) * stride;
    for (let s = 0; s + c <= n; s++) {
      let prefixOk;
      if (s === 0) prefixOk = i === 0;
      else prefixOk = line[s - 1] !== 1 && !!F[i * stride + s - 1];
      if (!prefixOk) continue;
      if (zPref[s + c] - zPref[s] !== 0) continue;
      if (i + 1 < k) {
        // More blocks follow: the separator cell s+c must exist (a block
        // ending exactly at the line's end leaves them no room).
        if (s + c >= n) continue;
        if (line[s + c] === 1) continue;
        if (!B[bbase + s + c + 1]) continue;
      } else if (!B[bbase + s + c]) {
        continue;
      }
      diffArr[s]++;
      diffArr[s + c]--;
    }
  }
  let changed = false;
  let run = 0;
  for (let j = 0; j < n; j++) {
    run += diffArr[j];
    const pf = run > 0;
    let pe = false;
    if (line[j] !== 1) {
      for (let i = 0; i <= k; i++) {
        if (F[i * stride + j] && B[i * stride + j + 1]) {
          pe = true;
          break;
        }
      }
    }
    if (line[j] === 1) {
      if (!pf) return 0;
    } else if (line[j] === 0) {
      if (!pe) return 0;
    } else {
      if (!pf && !pe) return 0;
      if (pf && !pe) {
        line[j] = 1;
        changed = true;
      } else if (pe && !pf) {
        line[j] = 0;
        changed = true;
      }
    }
  }
  return changed ? 2 : 1;
}

// ---------- placement counting / enumeration ----------
// Count consistent placements of a line's blocks (capped at COUNT_CAP+1)
// and enumerate them. Used to branch on a whole line's placements instead
// of a single cell: each branch fixes an entire line, which prunes the
// search far harder than cell branching on dense random puzzles.
const COUNT_CAP = 64;
let PCbuf = new Int32Array(0);
let SCbuf = new Int32Array(0);
let oPref = new Int32Array(0);

function ensureCountScratch(k, n) {
  const need = (k + 1) * (n + 1);
  if (PCbuf.length < need) {
    PCbuf = new Int32Array(need);
    SCbuf = new Int32Array(need);
  }
  if (oPref.length < n + 1) oPref = new Int32Array(n + 1);
  if (zPref.length < n + 1) zPref = new Int32Array(n + 1);
}

// Fills PC/SC buffers; returns the number of consistent placements,
// capped at COUNT_CAP + 1.
function computeCounts(clue, line, n) {
  const k = clue.length;
  ensureCountScratch(k, n);
  const stride = n + 1;
  const PC = PCbuf;
  const SC = SCbuf;
  zPref[0] = 0;
  oPref[0] = 0;
  for (let j = 0; j < n; j++) {
    zPref[j + 1] = zPref[j] + (line[j] === 0 ? 1 : 0);
    oPref[j + 1] = oPref[j] + (line[j] === 1 ? 1 : 0);
  }
  // PC[i][j]: ways to place the first i blocks inside prefix [0, j).
  PC[0] = 1;
  for (let j = 1; j <= n; j++) PC[j] = PC[j - 1] && line[j - 1] !== 1 ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const c = clue[i - 1];
    const base = i * stride;
    PC[base] = 0;
    for (let j = 1; j <= n; j++) {
      let v = line[j - 1] !== 1 ? PC[base + j - 1] : 0;
      if (j >= c && zPref[j] - zPref[j - c] === 0) {
        if (j - c === 0) {
          if (i - 1 === 0) v += 1;
        } else if (line[j - c - 1] !== 1) v += PC[(i - 1) * stride + j - c - 1];
      }
      PC[base + j] = v > COUNT_CAP ? COUNT_CAP + 1 : v;
    }
  }
  // SC[i][j]: ways to place blocks i..k-1 inside suffix [j, n).
  const kb = k * stride;
  SC[kb + n] = 1;
  for (let j = n - 1; j >= 0; j--) SC[kb + j] = SC[kb + j + 1] && line[j] !== 1 ? 1 : 0;
  for (let i = k - 1; i >= 0; i--) {
    const c = clue[i];
    const base = i * stride;
    SC[base + n] = 0;
    for (let j = n - 1; j >= 0; j--) {
      let v = line[j] !== 1 ? SC[base + j + 1] : 0;
      if (j + c <= n && zPref[j + c] - zPref[j] === 0) {
        if (j + c === n) {
          if (i + 1 === k) v += 1;
        } else if (line[j + c] !== 1) v += SC[(i + 1) * stride + j + c + 1];
      }
      SC[base + j] = v > COUNT_CAP ? COUNT_CAP + 1 : v;
    }
  }
  return PC[k * stride + n];
}

// Enumerate the line's consistent placements (at most COUNT_CAP) into
// `out` as Int8Array(0/1) rows. Requires computeCounts-compatible state;
// recomputes the counts itself. Returns how many were found.
function enumeratePlacements(clue, line, n, out) {
  const k = clue.length;
  const total = computeCounts(clue, line, n);
  if (total === 0) return 0;
  const stride = n + 1;
  const SC = SCbuf;
  const cur = new Int8Array(n);
  let found = 0;
  function rec(i, pos) {
    if (found >= COUNT_CAP) return;
    if (i === k) {
      // Cells from the last block's end to n must all be empty.
      const end = pos > 0 ? pos - 1 : 0;
      if (oPref[n] - oPref[end] !== 0) return;
      const p = new Int8Array(n);
      p.set(cur);
      out.push(p);
      found++;
      return;
    }
    const c = clue[i];
    for (let s = pos; s + c <= n; s++) {
      if (found >= COUNT_CAP) return;
      // The gap before this block must hold no filled cell; it only grows
      // with s, so a filled cell here ends the loop.
      const gapStart = pos > 0 ? pos - 1 : 0;
      if (oPref[s] - oPref[gapStart] !== 0) break;
      if (zPref[s + c] - zPref[s] !== 0) continue;
      if (i + 1 < k) {
        // More blocks follow: the separator cell s+c must exist.
        if (s + c >= n) continue;
        if (!SC[(i + 1) * stride + s + c + 1]) continue;
      } else if (oPref[n] - oPref[s + c] !== 0) {
        continue;
      }
      for (let j = s; j < s + c; j++) cur[j] = 1;
      rec(i + 1, s + c + 1);
      for (let j = s; j < s + c; j++) cur[j] = 0;
    }
  }
  rec(0, 0);
  return found;
}

// Pick the row/column with the fewest consistent placements (more than 1,
// at most COUNT_CAP). Only lines with few unknowns can have few placements,
// so lines with many unknowns are skipped cheaply. Returns null when no
// line qualifies (caller falls back to cell branching).
function pickBranchLine(grid, W, H, rowClues, colClues) {
  const line = new Int8Array(W > H ? W : H);
  let best = null;
  for (let r = 0; r < H; r++) {
    let unk = 0;
    for (let c = 0; c < W; c++) {
      line[c] = grid[r * W + c];
      if (line[c] === -1) unk++;
    }
    if (unk === 0 || unk > 12) continue;
    const cnt = computeCounts(rowClues[r], line, W);
    if (cnt <= 1 || cnt > COUNT_CAP) continue;
    if (best === null || cnt < best.count) {
      best = { isRow: true, idx: r, count: cnt, clue: rowClues[r], n: W, lineCopy: line.slice(0, W) };
    }
    if (cnt === 2) break;
  }
  for (let c = 0; c < W; c++) {
    let unk = 0;
    for (let r = 0; r < H; r++) {
      line[r] = grid[r * W + c];
      if (line[r] === -1) unk++;
    }
    if (unk === 0 || unk > 12) continue;
    const cnt = computeCounts(colClues[c], line, H);
    if (cnt <= 1 || cnt > COUNT_CAP) continue;
    if (best === null || cnt < best.count) {
      best = { isRow: false, idx: c, count: cnt, clue: colClues[c], n: H, lineCopy: line.slice(0, H) };
    }
    if (cnt === 2) break;
  }
  return best;
}

// ---------- propagation ----------
// Returns 0 = contradiction, 1 = solved, 2 = stalled, 3 = work budget hit.
// `limit` is the absolute LINE_SOLVES_TOTAL cap for this puzzle.
// Only the seeded rows/columns start dirty: a child node inherits a
// fixed-point grid, so only lines through a changed cell can learn more.
// The root seeds every line; a branch seeds the lines it changed.
function propagate(grid, W, H, rowClues, colClues, limit, seedRows, seedCols) {
  const dirtyR = new Uint8Array(H);
  const dirtyC = new Uint8Array(W);
  const rQ = [];
  const cQ = [];
  for (const r of seedRows) {
    if (!dirtyR[r]) {
      dirtyR[r] = 1;
      rQ.push(r);
    }
  }
  for (const c of seedCols) {
    if (!dirtyC[c]) {
      dirtyC[c] = 1;
      cQ.push(c);
    }
  }
  const line = new Int8Array(W > H ? W : H);
  let unknown = 0;
  for (let i = 0; i < W * H; i++) if (grid[i] === -1) unknown++;
  while (rQ.length > 0 || cQ.length > 0) {
    if (LINE_SOLVES_TOTAL >= limit || LINE_SOLVES_TOTAL >= MAX_LINE_SOLVES_TOTAL) {
      return 3;
    }
    while (rQ.length > 0) {
      const r = rQ.pop();
      dirtyR[r] = 0;
      for (let c = 0; c < W; c++) line[c] = grid[r * W + c];
      const st = solveLine(rowClues[r], line, W);
      if (st === 0) return 0;
      if (st === 2) {
        for (let c = 0; c < W; c++) {
          if (line[c] !== grid[r * W + c]) {
            grid[r * W + c] = line[c];
            unknown--;
            if (!dirtyC[c]) {
              dirtyC[c] = 1;
              cQ.push(c);
            }
          }
        }
      }
      if (LINE_SOLVES_TOTAL >= limit || LINE_SOLVES_TOTAL >= MAX_LINE_SOLVES_TOTAL) {
        return 3;
      }
    }
    while (cQ.length > 0) {
      const c = cQ.pop();
      dirtyC[c] = 0;
      for (let r = 0; r < H; r++) line[r] = grid[r * W + c];
      const st = solveLine(colClues[c], line, H);
      if (st === 0) return 0;
      if (st === 2) {
        for (let r = 0; r < H; r++) {
          if (line[r] !== grid[r * W + c]) {
            grid[r * W + c] = line[r];
            unknown--;
            if (!dirtyR[r]) {
              dirtyR[r] = 1;
              rQ.push(r);
            }
          }
        }
      }
      if (LINE_SOLVES_TOTAL >= limit || LINE_SOLVES_TOTAL >= MAX_LINE_SOLVES_TOTAL) {
        return 3;
      }
    }
  }
  return unknown === 0 ? 1 : 2;
}

// ---------- search ----------
function countUnknown(grid) {
  let u = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) u++;
  return u;
}

// Branch cell: the unknown cell of the row/column with the fewest unknowns.
function pickBranch(grid, W, H) {
  let bestLine = -1;
  let bestIsRow = true;
  let bestU = Infinity;
  for (let r = 0; r < H; r++) {
    let u = 0;
    for (let c = 0; c < W; c++) if (grid[r * W + c] === -1) u++;
    if (u > 0 && u < bestU) {
      bestU = u;
      bestIsRow = true;
      bestLine = r;
      if (u === 1) break;
    }
  }
  for (let c = 0; c < W; c++) {
    let u = 0;
    for (let r = 0; r < H; r++) if (grid[r * W + c] === -1) u++;
    if (u > 0 && u < bestU) {
      bestU = u;
      bestIsRow = false;
      bestLine = c;
      if (u === 1) break;
    }
  }
  if (bestLine < 0) return null;
  if (bestIsRow) {
    for (let c = 0; c < W; c++) if (grid[bestLine * W + c] === -1) return [bestLine, c];
  } else {
    for (let r = 0; r < H; r++) if (grid[r * W + bestLine] === -1) return [r, bestLine];
  }
  return null;
}

// Probing with consensus: for each unknown cell, try it filled and empty
// (each trial propagated to its fixed point). A value that contradicts
// fixes the cell to the other value — and the whole successful trial's
// grid is kept. When neither value contradicts, the cells both trials
// agree on are forced regardless of this cell, so they are set too, and
// the grid is re-propagated. Rounds repeat until a full pass moves
// nothing. This consensus step is what cracks dense random puzzles, where
// plain line solving fixes almost nothing and single-cell contradiction
// probing finds nothing. Returns 0 = contradiction, 1 = solved,
// 2 = stalled, 3 = work budget hit. Mutates `grid`. `maxProbes` caps the
// trial propagations (work budget, not time).
function probe(grid, W, H, rowClues, colClues, limit, maxProbes, allRows, allCols) {
  let probes = 0;
  for (;;) {
    let moved = false;
    for (let idx = 0; idx < W * H; idx++) {
      if (grid[idx] !== -1) continue;
      const r = (idx / W) | 0;
      const c = idx % W;
      if (probes + 2 > maxProbes) return 3;
      // Trial: cell filled.
      const a = grid.slice();
      a[idx] = 1;
      const sa = propagate(a, W, H, rowClues, colClues, limit, [r], [c]);
      probes++;
      if (sa === 3) return 3;
      if (sa === 1) {
        grid.set(a);
        return 1;
      }
      // Trial: cell empty.
      const b = grid.slice();
      b[idx] = 0;
      const sb = propagate(b, W, H, rowClues, colClues, limit, [r], [c]);
      probes++;
      if (sb === 3) return 3;
      if (sb === 1) {
        grid.set(b);
        return 1;
      }
      if (sa === 0 && sb === 0) return 0;
      if (sa === 0) {
        grid.set(b);
        moved = true;
        continue;
      }
      if (sb === 0) {
        grid.set(a);
        moved = true;
        continue;
      }
      // Both trials stuck: keep the cells they agree on.
      const seedRows = [];
      const seedCols = [];
      let changed = false;
      for (let i = 0; i < W * H; i++) {
        if (grid[i] === -1 && a[i] !== -1 && a[i] === b[i]) {
          grid[i] = a[i];
          seedRows.push((i / W) | 0);
          seedCols.push(i % W);
          changed = true;
        }
      }
      if (changed) {
        moved = true;
        const st = propagate(grid, W, H, rowClues, colClues, limit, seedRows, seedCols);
        if (st === 0) return 0;
        if (st === 3) return 3;
        if (st === 1) return 1;
      }
    }
    if (!moved) return 2;
  }
}

function solvePuzzle(puzzle) {
  const { W, H, rowClues, colClues } = puzzle;
  const limit = LINE_SOLVES_TOTAL + MAX_LINE_SOLVES_PER_PUZZLE;
  const grid = new Int8Array(W * H).fill(-1);
  const allRows = [];
  for (let r = 0; r < H; r++) allRows.push(r);
  const allCols = [];
  for (let c = 0; c < W; c++) allCols.push(c);
  let st = propagate(grid, W, H, rowClues, colClues, limit, allRows, allCols);
  if (st === 1) return { grid, solved: true };
  if (st === 2) {
    // Probing is the workhorse on dense random puzzles: plain line solving
    // fixes almost nothing there, but probing each unknown cell both ways
    // forces many cells and usually collapses the puzzle.
    st = probe(grid, W, H, rowClues, colClues, limit, MAX_PROBES_PER_PUZZLE, allRows, allCols);
    if (st === 1) return { grid, solved: true };
  }
  let best = grid.slice();
  let bestUnknown = countUnknown(grid);
  if (st === 0 || st === 3) return { grid: best, solved: false };
  let nodes = 0;
  const stack = [grid];
  while (stack.length > 0) {
    if (nodes >= MAX_NODES_PER_PUZZLE || LINE_SOLVES_TOTAL >= MAX_LINE_SOLVES_TOTAL) break;
    const g = stack.pop();
    // Branch on a whole line's placements when a line has few of them;
    // each branch fixes an entire line. Fall back to single-cell branching
    // when every line still has many placements.
    const bl = pickBranchLine(g, W, H, rowClues, colClues);
    if (bl !== null) {
      const placements = [];
      enumeratePlacements(bl.clue, bl.lineCopy, bl.n, placements);
      if (placements.length === 0) continue;
      for (let p = placements.length - 1; p >= 0; p--) {
        const child = g.slice();
        const seedRows = [];
        const seedCols = [];
        if (bl.isRow) {
          for (let c = 0; c < bl.n; c++) {
            if (placements[p][c] !== child[bl.idx * W + c]) seedCols.push(c);
            child[bl.idx * W + c] = placements[p][c];
          }
          seedRows.push(bl.idx);
        } else {
          for (let r = 0; r < bl.n; r++) {
            if (placements[p][r] !== child[r * W + bl.idx]) seedRows.push(r);
            child[r * W + bl.idx] = placements[p][r];
          }
          seedCols.push(bl.idx);
        }
        nodes++;
        const st2 = propagate(child, W, H, rowClues, colClues, limit, seedRows, seedCols);
        if (st2 === 0) continue;
        if (st2 === 3) return { grid: best, solved: false };
        if (st2 === 1) return { grid: child, solved: true };
        const unk = countUnknown(child);
        if (unk < bestUnknown) {
          bestUnknown = unk;
          best = child.slice();
        }
        stack.push(child);
      }
      continue;
    }
    const branch = pickBranch(g, W, H);
    if (branch === null) continue;
    const [br, bc] = branch;
    // Try filled first, then empty (pushed in reverse so filled pops first).
    for (let t = 1; t >= 0; t--) {
      const v = t === 1 ? 1 : 0;
      const child = g.slice();
      child[br * W + bc] = v;
      nodes++;
      const st2 = propagate(child, W, H, rowClues, colClues, limit, [br], [bc]);
      if (st2 === 0) continue;
      if (st2 === 3) return { grid: best, solved: false };
      if (st2 === 1) return { grid: child, solved: true };
      const unk = countUnknown(child);
      if (unk < bestUnknown) {
        bestUnknown = unk;
        best = child.slice();
      }
      stack.push(child);
    }
  }
  return { grid: best, solved: false };
}

// ---------- driver ----------
function parsePuzzle(text) {
  const lines = text.split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const W = Number(parts[0]);
  const H = Number(parts[1]);
  const parseClue = (s) => {
    const t = (s ?? '0').trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rowClues = [];
  for (let r = 0; r < H; r++) rowClues.push(parseClue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < W; c++) colClues.push(parseClue(lines[1 + H + c]));
  return { W, H, rowClues, colClues };
}

function gridToText(grid, W, H) {
  const rows = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid[r * W + c] === 1 ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

const ids = readdirSync(INPUT_DIR).sort();
for (const id of ids) {
  const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
  const puzzle = parsePuzzle(text);
  const res = solvePuzzle(puzzle);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridToText(res.grid, puzzle.W, puzzle.H));
}
