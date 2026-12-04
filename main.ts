// Nonogram solver entry for make.fun nonogram-solver-01-run-20261202.
// Deterministic: no clock reads, no randomness. Work is budgeted in
// deterministic units (line-solver DP work) per instance size tier.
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

// Block-boundary DP line solver with a pattern cache.
// State (i, b): first b blocks placed within [0, i), cell i-1 empty or i == 0.
function makeLineSolver(clues, n) {
  const B = clues.length;
  const L = Int32Array.from(clues);
  const W1 = B + 1;
  const fwd = new Uint8Array((n + 1) * W1);
  const bwd = new Uint8Array((n + 1) * W1);
  const prefEmpty = new Int32Array(n + 1);
  const forced = new Int8Array(n);
  const cache = new Map();

  function solveInner(vals, ctx) {
    ctx.ops += (n + 1) * W1 * 2 + n * 4;
    prefEmpty[0] = 0;
    for (let i = 0; i < n; i++) prefEmpty[i + 1] = prefEmpty[i] + (vals[i] === EMPTY ? 1 : 0);
    const blockFits = (s, len) => prefEmpty[s + len] - prefEmpty[s] === 0;
    fwd.fill(0);
    fwd[0] = 1;
    for (let i = 0; i <= n; i++) {
      for (let b = 0; b <= B; b++) {
        if (!fwd[i * W1 + b]) continue;
        if (i < n && vals[i] !== FILLED) fwd[(i + 1) * W1 + b] = 1;
        if (b < B) {
          const len = L[b];
          if (i + len <= n && blockFits(i, len)) {
            if (i + len === n) fwd[n * W1 + b + 1] = 1;
            else if (vals[i + len] !== FILLED) fwd[(i + len + 1) * W1 + b + 1] = 1;
          }
        }
      }
    }
    if (!fwd[n * W1 + B]) return null;
    bwd.fill(0);
    bwd[n * W1 + B] = 1;
    for (let i = n; i >= 0; i--) {
      for (let b = B; b >= 0; b--) {
        if (i === n && b === B) continue;
        let ok = 0;
        if (i < n && vals[i] !== FILLED && bwd[(i + 1) * W1 + b]) ok = 1;
        if (!ok && b < B) {
          const len = L[b];
          if (i + len <= n && blockFits(i, len)) {
            if (i + len === n) { if (b + 1 === B) ok = 1; }
            else if (vals[i + len] !== FILLED && bwd[(i + len + 1) * W1 + b + 1]) ok = 1;
          }
        }
        bwd[i * W1 + b] = ok;
      }
    }
    for (let i = 0; i < n; i++) {
      let canEmpty = false;
      let canFilled = false;
      if (vals[i] !== FILLED) {
        for (let b = 0; b <= B && !canEmpty; b++) {
          if (fwd[i * W1 + b] && bwd[(i + 1) * W1 + b]) canEmpty = true;
        }
        for (let b = 0; b < B && !canEmpty; b++) {
          const s = i - L[b];
          if (s >= 0 && fwd[s * W1 + b] && blockFits(s, L[b]) && bwd[(i + 1) * W1 + b + 1]) canEmpty = true;
        }
      }
      if (vals[i] !== EMPTY) {
        for (let b = 0; b < B && !canFilled; b++) {
          const len = L[b];
          const sMin = Math.max(0, i - len + 1);
          const sMax = Math.min(i, n - len);
          for (let s = sMin; s <= sMax; s++) {
            if (!fwd[s * W1 + b] || !blockFits(s, len)) continue;
            if (s + len === n) { if (b + 1 === B) { canFilled = true; break; } }
            else if (vals[s + len] !== FILLED && bwd[(s + len + 1) * W1 + b + 1]) { canFilled = true; break; }
          }
        }
      }
      if (!canEmpty && !canFilled) return null;
      forced[i] = canEmpty && canFilled ? UNKNOWN : canFilled ? FILLED : EMPTY;
    }
    return forced;
  }

  function solve(vals, ctx) {
    let h = 2166136261;
    for (let i = 0; i < n; i++) { h ^= vals[i] + 2; h = Math.imul(h, 16777619); }
    const hit = cache.get(h);
    if (hit) {
      let same = true;
      for (let i = 0; i < n; i++) if (hit.pat[i] !== vals[i]) { same = false; break; }
      if (same) { ctx.ops += n; return hit.res; }
    }
    const res = solveInner(vals, ctx);
    if (cache.size < 200000) {
      cache.set(h, {
        pat: Int8Array.from(vals.subarray ? vals.subarray(0, n) : vals),
        res: res === null ? null : Int8Array.from(res),
      });
    }
    return res;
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
  const rowSolvers = p.rows.map((c) => makeLineSolver(c, width));
  const colSolvers = p.cols.map((c) => makeLineSolver(c, height));
  const nLines = height + width;
  const large = cells > 2600;

  let budget;
  if (cells <= 600) budget = 50000000;
  else if (cells <= 1000) budget = 80000000;
  else if (cells <= 2600) budget = 400000000;
  else budget = 650000000;

  const ctx = { ops: 0, budget, fallback: null };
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

  function probeLimitFor(depth) {
    if (!large) return depth <= 1 ? 100000 : 80;
    if (depth === 0) return 300;
    if (depth <= 2) return 150;
    return 60;
  }

  function search(grid, depth, seedLines) {
    if (depth > 4000) return { status: 'budget' };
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
      let progress = false;
      let changed = [];
      let bestBranch = null;
      let bestScore = -1;
      for (const cell of candidates(grid, rowU, colU, probeLimitFor(depth))) {
        if (grid[cell] !== UNKNOWN) continue;
        ctx.ops += cells * 6;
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
        for (let i = 0; i < cells; i++) {
          if (grid[i] === UNKNOWN && g1[i] !== UNKNOWN && g1[i] === g0[i]) {
            grid[i] = g1[i];
            changed.push(i);
            progress = true;
          }
        }
        const k1 = countKnown(g1);
        const k0 = countKnown(g0);
        const score = Math.min(k1, k0) - knownBefore;
        if (score > bestScore) { bestScore = score; bestBranch = { cell, g1, g0, k1, k0 }; }
      }
      if (progress) {
        seed = [];
        for (const c of changed) for (const l of cellLines(c)) seed.push(l);
        continue;
      }
      if (bestBranch === null) return { status: 'contradiction' };
      const branches = large && bestBranch.k0 > bestBranch.k1
        ? [bestBranch.g0, bestBranch.g1]
        : [bestBranch.g1, bestBranch.g0];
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
