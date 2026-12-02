// Nonogram solver entry for make.fun nonogram-solver-01-run-20261202.
// Deterministic: no clock reads, no randomness. Work is budgeted in
// deterministic units (line-solver DP state visits) per instance size tier.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => {
    const t = l.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// Exact line solver: forward/backward DP over the block automaton.
// State (b, run): run = 0 means between blocks (next block is b);
// run > 0 means inside block b having placed `run` filled cells.
function makeLineSolver(clues, n, id) {
  const B = clues.length;
  let lmax = 0;
  for (const c of clues) if (c > lmax) lmax = c;
  const stride = lmax + 1;
  const S = (B + 1) * stride;
  const idx = (b, run) => b * stride + run;
  const trans0 = new Int32Array(S).fill(-1);
  const trans1 = new Int32Array(S).fill(-1);
  for (let b = 0; b <= B; b++) {
    for (let run = 0; run <= lmax; run++) {
      const s = idx(b, run);
      if (run === 0) {
        trans0[s] = idx(b, 0);
        trans1[s] = b < B ? idx(b, 1) : -1;
      } else if (b < B && run <= clues[b]) {
        trans0[s] = run === clues[b] ? idx(b + 1, 0) : -1;
        trans1[s] = run < clues[b] ? idx(b, run + 1) : -1;
      }
    }
  }
  const accept = new Uint8Array(S);
  accept[idx(B, 0)] = 1;
  if (B > 0) accept[idx(B - 1, clues[B - 1])] = 1;

  // vals: Int8Array(n) of UNKNOWN/EMPTY/FILLED.
  // Returns Int8Array(n) of forced values (UNKNOWN = not forced), or null on contradiction.
  function solve(vals, ctx) {
    let key = null;
    if (ctx.cache) {
      let pat = '';
      for (let i = 0; i < n; i++) pat += vals[i] === UNKNOWN ? '2' : vals[i] === FILLED ? '1' : '0';
      key = id + '|' + pat;
      const hit = ctx.cache.get(key);
      if (hit !== undefined) {
        ctx.ops += n;
        return hit;
      }
    }
    const fwd = new Array(n + 1);
    fwd[0] = [idx(0, 0)];
    for (let i = 0; i < n; i++) {
      const cur = fwd[i];
      const seen = new Uint8Array(S);
      const next = [];
      const v = vals[i];
      for (const s of cur) {
        ctx.ops++;
        if (v !== FILLED) {
          const t = trans0[s];
          if (t >= 0 && !seen[t]) { seen[t] = 1; next.push(t); }
        }
        if (v !== EMPTY) {
          const t = trans1[s];
          if (t >= 0 && !seen[t]) { seen[t] = 1; next.push(t); }
        }
      }
      if (next.length === 0) {
        if (key !== null) ctx.cache.set(key, null);
        return null;
      }
      fwd[i + 1] = next;
    }
    let anyAccept = false;
    for (const s of fwd[n]) if (accept[s]) { anyAccept = true; break; }
    if (!anyAccept) {
      if (key !== null) ctx.cache.set(key, null);
      return null;
    }
    const bwd = new Uint8Array((n + 1) * S);
    for (const s of fwd[n]) if (accept[s]) bwd[n * S + s] = 1;
    for (let i = n - 1; i >= 0; i--) {
      const v = vals[i];
      const base = i * S;
      const nbase = (i + 1) * S;
      for (const s of fwd[i]) {
        ctx.ops++;
        let ok = 0;
        if (v !== FILLED) {
          const t = trans0[s];
          if (t >= 0 && bwd[nbase + t]) ok = 1;
        }
        if (!ok && v !== EMPTY) {
          const t = trans1[s];
          if (t >= 0 && bwd[nbase + t]) ok = 1;
        }
        bwd[base + s] = ok;
      }
    }
    const forced = new Int8Array(n).fill(UNKNOWN);
    for (let i = 0; i < n; i++) {
      const v = vals[i];
      let can0 = false;
      let can1 = false;
      const nbase = (i + 1) * S;
      for (const s of fwd[i]) {
        if (v !== FILLED) {
          const t = trans0[s];
          if (t >= 0 && bwd[nbase + t]) can0 = true;
        }
        if (v !== EMPTY) {
          const t = trans1[s];
          if (t >= 0 && bwd[nbase + t]) can1 = true;
        }
        if (can0 && can1) break;
      }
      if (!can0 && !can1) {
        if (key !== null) ctx.cache.set(key, null);
        return null;
      }
      if (can0 && !can1) forced[i] = EMPTY;
      else if (can1 && !can0) forced[i] = FILLED;
    }
    if (key !== null) ctx.cache.set(key, forced);
    return forced;
  }
  return { solve, n };
}

function clueOfLine(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function verify(grid, p) {
  const { width, height } = p;
  const line = [];
  for (let y = 0; y < height; y++) {
    line.length = 0;
    for (let x = 0; x < width; x++) line.push(grid[y * width + x]);
    if (!sameClue(clueOfLine(line), p.rows[y])) return false;
  }
  for (let x = 0; x < width; x++) {
    line.length = 0;
    for (let y = 0; y < height; y++) line.push(grid[y * width + x]);
    if (!sameClue(clueOfLine(line), p.cols[x])) return false;
  }
  return true;
}

function solveInstance(p) {
  const { width, height } = p;
  const cells = width * height;
  const rowSolvers = p.rows.map((c, y) => makeLineSolver(c, width, 'r' + y));
  const colSolvers = p.cols.map((c, x) => makeLineSolver(c, height, 'c' + x));
  const nLines = height + width;

  let budget;
  if (cells <= 600) budget = 50000000;
  else if (cells <= 1000) budget = 80000000;
  else if (cells <= 2600) budget = 140000000;
  else budget = 340000000;
  const probeLimit = 100000;

  const ctx = { ops: 0, budget, cache: new Map(), fallback: null };

  const scratchRow = new Int8Array(width);
  const scratchCol = new Int8Array(height);

  function lineVals(grid, line) {
    if (line < height) {
      const y = line;
      for (let x = 0; x < width; x++) scratchRow[x] = grid[y * width + x];
      return scratchRow;
    }
    const x = line - height;
    for (let y = 0; y < height; y++) scratchCol[y] = grid[y * width + x];
    return scratchCol;
  }

  // Returns 'ok' | 'contradiction' | 'budget'.
  // seedLines: lines to start from (null = all lines). A grid that was already
  // propagated to a fixpoint only needs the lines of cells changed since.
  function propagate(grid, seedLines) {
    const queue = [];
    const inqueue = new Uint8Array(nLines);
    if (seedLines === null) {
      for (let l = 0; l < nLines; l++) { queue.push(l); inqueue[l] = 1; }
    } else {
      for (const l of seedLines) if (!inqueue[l]) { queue.push(l); inqueue[l] = 1; }
    }
    let head = 0;
    while (head < queue.length) {
      if (ctx.ops > ctx.budget) return 'budget';
      const line = queue[head++];
      inqueue[line] = 0;
      const solver = line < height ? rowSolvers[line] : colSolvers[line - height];
      const forced = solver.solve(lineVals(grid, line), ctx);
      if (forced === null) return 'contradiction';
      const n = solver.n;
      for (let i = 0; i < n; i++) {
        const f = forced[i];
        if (f === UNKNOWN) continue;
        const cell = line < height ? line * width + i : i * width + (line - height);
        if (grid[cell] === UNKNOWN) {
          grid[cell] = f;
          const cross = line < height ? height + i : i;
          if (!inqueue[cross]) { queue.push(cross); inqueue[cross] = 1; }
        } else if (grid[cell] !== f) {
          return 'contradiction';
        }
      }
    }
    return 'ok';
  }

  function unknownCounts(grid) {
    const rowU = new Int32Array(height);
    const colU = new Int32Array(width);
    let total = 0;
    for (let y = 0; y < height; y++) {
      for (let x = 0; x < width; x++) {
        if (grid[y * width + x] === UNKNOWN) { rowU[y]++; colU[x]++; total++; }
      }
    }
    return { rowU, colU, total };
  }

  function candidates(grid, rowU, colU, limit) {
    const list = [];
    for (let y = 0; y < height; y++) {
      for (let x = 0; x < width; x++) {
        const cell = y * width + x;
        if (grid[cell] === UNKNOWN) list.push(cell);
      }
    }
    list.sort((a, b) => {
      const ax = a % width, ay = (a / width) | 0;
      const bx = b % width, by = (b / width) | 0;
      const sa = rowU[ay] + colU[ax];
      const sb = rowU[by] + colU[bx];
      if (sa !== sb) return sa - sb;
      const pa = rowU[ay] * colU[ax];
      const pb = rowU[by] * colU[bx];
      if (pa !== pb) return pa - pb;
      return a - b;
    });
    return list.slice(0, limit);
  }

  function cellLines(cell) {
    return [(cell / width) | 0, height + (cell % width)];
  }

  function countKnown(grid) {
    let k = 0;
    for (let i = 0; i < cells; i++) if (grid[i] !== UNKNOWN) k++;
    return k;
  }

  // Returns { status: 'solved', grid } | { status: 'contradiction' } | { status: 'budget' }.
  function search(grid, depth, seedLines) {
    let seed = seedLines;
    for (;;) {
      const r = propagate(grid, seed);
      seed = null;
      if (r === 'contradiction') return { status: 'contradiction' };
      if (r === 'budget') return { status: 'budget' };
      if (depth === 0) ctx.fallback = grid.slice();
      const { rowU, colU, total } = unknownCounts(grid);
      if (total === 0) {
        return verify(grid, p) ? { status: 'solved', grid } : { status: 'contradiction' };
      }
      const knownBefore = cells - total;
      // Probing round. Remember the most constraining probed cell for branching.
      let progress = false;
      let changed = [];
      let bestBranch = null;
      let bestScore = -1;
      for (const cell of candidates(grid, rowU, colU, depth <= 1 ? probeLimit : 80)) {
        if (grid[cell] !== UNKNOWN) continue;
        ctx.ops += cells * 6; // grid clones, intersection and known-count scans
        if (ctx.ops > ctx.budget) return { status: 'budget' };
        const lines = cellLines(cell);
        const g1 = grid.slice();
        g1[cell] = FILLED;
        const r1 = propagate(g1, lines);
        if (r1 === 'contradiction') { grid[cell] = EMPTY; changed.push(cell); progress = true; continue; }
        if (r1 === 'budget') return { status: 'budget' };
        const g0 = grid.slice();
        g0[cell] = EMPTY;
        const r0 = propagate(g0, lines);
        if (r0 === 'contradiction') { grid[cell] = FILLED; changed.push(cell); progress = true; continue; }
        if (r0 === 'budget') return { status: 'budget' };
        // Cells forced the same way in both branches are forced outright.
        // Deductions stay valid as other deductions land, so collect them all
        // in one pass instead of restarting after each one.
        for (let i = 0; i < cells; i++) {
          if (grid[i] === UNKNOWN && g1[i] !== UNKNOWN && g1[i] === g0[i]) {
            grid[i] = g1[i];
            changed.push(i);
            progress = true;
          }
        }
        const score = Math.min(countKnown(g1), countKnown(g0)) - knownBefore;
        if (score > bestScore) { bestScore = score; bestBranch = { cell, g1, g0 }; }
      }
      if (progress) {
        seed = [];
        for (const c of changed) for (const l of cellLines(c)) seed.push(l);
        continue;
      }
      // Branch on the most constraining probed cell, most-forced branch first.
      if (bestBranch === null) return { status: 'contradiction' };
      const branches = [bestBranch.g1, bestBranch.g0];
      for (const g of branches) {
        const res = search(g, depth + 1, []);
        if (res.status === 'solved') return res;
        if (res.status === 'budget') return res;
      }
      return { status: 'contradiction' };
    }
  }

  const grid = new Int8Array(cells).fill(UNKNOWN);
  const res = search(grid, 0, null);
  if (res.status === 'solved') return res.grid;
  if (ctx.fallback) return ctx.fallback;
  return grid;
}

function main() {
  const ids = readdirSync(INPUT_DIR).sort();
  for (const id of ids) {
    const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
    const p = parsePuzzle(text);
    const grid = solveInstance(p);
    const rows = [];
    for (let y = 0; y < p.height; y++) {
      let row = '';
      for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
      rows.push(row);
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), rows.join('\n') + '\n');
  }
}

main();
