// Exact TypeScript port of SIXTEEN_3 cellular automaton rules and selftests from organism/pixels.py

export type LifeRule = 'monotone' | 'conway';
export type LifeBoundary = 'toroidal' | 'dead';
export type LifeSeed = 'bcluster' | 'phases' | 'upgrade' | 'glider' | 'random' | 'organism';

const NB_OFF: [number, number][] = [
  [-1, -1], [-1, 0], [-1, 1],
  [0, -1],           [0, 1],
  [1, -1],  [1, 0],  [1, 1],
];

export function nbCounts(
  grid: Uint8Array,
  W: number,
  H: number,
  x: number,
  y: number,
  boundary: LifeBoundary = 'toroidal',
): [number, number, number, number] {
  let nN = 0;
  let nT = 0;
  let nF = 0;
  let nB = 0;
  for (let i = 0; i < 8; i++) {
    const dy = NB_OFF[i][0];
    const dx = NB_OFF[i][1];
    let nx = x + dx;
    let ny = y + dy;
    if (boundary === 'toroidal') {
      nx = (nx + W) % W;
      ny = (ny + H) % H;
    } else if (nx < 0 || nx >= W || ny < 0 || ny >= H) {
      continue;
    }
    const s = grid[ny * W + nx];
    if (s & 1) nN++;
    if (s & 2) nT++;
    if (s & 4) nF++;
    if (s & 8) nB++;
  }
  return [nN, nT, nF, nB];
}

export function stepMonotone(
  grid: Uint8Array,
  W: number,
  H: number,
  boundary: LifeBoundary = 'toroidal',
): Uint8Array {
  const out = new Uint8Array(grid);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const [nN, nT, nF, nB] = nbCounts(grid, W, H, x, y, boundary);
      let ns = grid[y * W + x];
      if (nB >= 2 || nT >= 2) ns |= 8;
      if (nF >= 2 || nN >= 2) ns |= 4;
      if (nT >= 2) ns |= 2;
      if (nN >= 2) ns |= 1;
      out[y * W + x] = ns;
    }
  }
  return out;
}

export function stepConway(
  grid: Uint8Array,
  W: number,
  H: number,
  boundary: LifeBoundary = 'toroidal',
): { next: Uint8Array; births: [number, number, number, number]; deaths: [number, number, number, number] } {
  const next = new Uint8Array(W * H);
  const births: [number, number, number, number] = [0, 0, 0, 0];
  const deaths: [number, number, number, number] = [0, 0, 0, 0];
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const counts = nbCounts(grid, W, H, x, y, boundary);
      const s = grid[y * W + x];
      let ns = 0;
      for (let b = 0; b < 4; b++) {
        const bit = 1 << b;
        const n = counts[b];
        const alive = (s & bit) !== 0;
        const survives = n === 3 || (alive && n === 2);
        if (survives) {
          ns |= bit;
          if (!alive) births[b]++;
        } else if (alive) {
          deaths[b]++;
        }
      }
      next[y * W + x] = ns;
    }
  }
  return { next, births, deaths };
}

export function stepHybrid(
  grid: Uint8Array,
  W: number,
  H: number,
  body: Uint8Array,
): Uint8Array {
  const out = new Uint8Array(W * H);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const i = y * W + x;
      const s = grid[i];
      let nN = 0;
      let nT = 0;
      let nF = 0;
      let nB = 0;
      let nbB = 0;
      for (let k = 0; k < 8; k++) {
        const nx = (x + NB_OFF[k][1] + W) % W;
        const ny = (y + NB_OFF[k][0] + H) % H;
        const j = ny * W + nx;
        const t = grid[j];
        if (t & 1) nN++;
        if (t & 2) nT++;
        if (t & 4) nF++;
        if (t & 8) nB++;
        if (body[j] && (t & 8)) nbB++;
      }
      if (body[i]) {
        let ns = s;
        if (nB >= 2 || nT >= 2) ns |= 8;
        if (nF >= 2 || nN >= 2) ns |= 4;
        if (nT >= 2) ns |= 2;
        if (nN >= 2) ns |= 1;
        out[i] = ns;
      } else {
        let ns = 0;
        const pairs: [number, number, number][] = [
          [1, nN, s & 1],
          [2, nT, s & 2],
          [4, nF, s & 4],
          [8, nB, s & 8],
        ];
        for (const [bit, n, c] of pairs) {
          if (n === 3 || (c && n === 2)) {
            ns |= bit;
          }
        }
        if (nbB >= 2) {
          ns |= 8;
        }
        out[i] = ns;
      }
    }
  }
  return out;
}

export function populations(grid: Uint8Array): [number, number, number, number] {
  let pN = 0;
  let pT = 0;
  let pF = 0;
  let pB = 0;
  for (let i = 0; i < grid.length; i++) {
    const s = grid[i];
    if (s & 1) pN++;
    if (s & 2) pT++;
    if (s & 4) pF++;
    if (s & 8) pB++;
  }
  return [pN, pT, pF, pB];
}

export function gridsEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

export function seedLifeGrid(
  name: LifeSeed,
  W: number,
  H: number,
  colonyCoords?: { x: number; y: number; mask: number }[],
): Uint8Array {
  const g = new Uint8Array(W * H);
  const cx = Math.floor(W / 2);
  const cy = Math.floor(H / 2);

  if (name === 'bcluster') {
    g.fill(1); // N sea
    g[cy * W + cx] = 8;
    if (cx + 1 < W) g[cy * W + cx + 1] = 8;
  } else if (name === 'phases') {
    g.fill(1);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        if (x < Math.floor(W / 3)) g[y * W + x] = 2;
        else if (x > Math.floor((2 * W) / 3)) g[y * W + x] = 4;
      }
    }
  } else if (name === 'upgrade') {
    g.fill(8); // B sea
    for (let y = cy - 2; y <= cy + 2; y++) {
      for (let x = cx - 3; x <= cx + 3; x++) {
        g[((y + H) % H) * W + ((x + W) % W)] = 2; // T-cluster
      }
    }
  } else if (name === 'glider') {
    const glider: [number, number][] = [[0, 1], [1, 2], [2, 0], [2, 1], [2, 2]];
    for (const [dy, dx] of glider) {
      g[((cy + dy) % H) * W + ((cx + dx) % W)] = 2;
    }
  } else if (name === 'organism' && colonyCoords) {
    for (const c of colonyCoords) {
      if (c.x >= 0 && c.x < W && c.y >= 0 && c.y < H) {
        g[c.y * W + c.x] |= c.mask;
      }
    }
  } else if (name === 'random') {
    for (let i = 0; i < g.length; i++) {
      g[i] = Math.floor(Math.random() * 16);
    }
  }
  return g;
}

export function parseHexPattern(raw: string): { width: number; height: number; cells: Uint8Array } | null {
  const lines = raw
    .split(/\r?\n/)
    .map((l) => l.trim())
    .filter((l) => l.length > 0 && !l.startsWith(';') && !l.startsWith('SIXTEEN3'));
  if (lines.length === 0) return null;
  const width = Math.max(...lines.map((l) => l.length));
  const height = lines.length;
  const cells = new Uint8Array(width * height);
  for (let y = 0; y < height; y++) {
    const row = lines[y];
    for (let x = 0; x < width; x++) {
      const ch = x < row.length ? row[x].toLowerCase() : '.';
      if (ch === '.') cells[y * width + x] = 0;
      else if (ch === '#') cells[y * width + x] = 2;
      else {
        const val = parseInt(ch, 16);
        cells[y * width + x] = Number.isNaN(val) ? 0 : val & 15;
      }
    }
  }
  return { width, height, cells };
}

export interface SelfTestResult {
  name: string;
  passed: boolean;
  detail: string;
}

// Exact port of life_selftest() from organism/pixels.py
export function runLifeSelftest(W = 30, H = 30): SelfTestResult[] {
  const results: SelfTestResult[] = [];

  // 1. Worked example: S={T,F}, counts nN=3 nT=2 nF=1 nB=3 -> {N,T,B}
  const small = new Uint8Array(9);
  small[4] = 2 | 4;
  const masks = [1, 1, 1 | 8, 2, 2, 4, 8, 8];
  for (let i = 0; i < NB_OFF.length; i++) {
    const x = 1 + NB_OFF[i][1];
    const y = 1 + NB_OFF[i][0];
    small[y * 3 + x] = masks[i];
  }
  const out1 = stepConway(small, 3, 3, 'toroidal').next;
  results.push({
    name: 'Conway lift worked example {T,F} → {N,T,B}',
    passed: out1[4] === (1 | 2 | 8),
    detail: `center mask = ${out1[4]} (expected 11 = {N,T,B})`,
  });

  // 2 & 3. Glider population conserved & translates (1,1) per 4 generations
  let g = seedLifeGrid('glider', W, H);
  const g0 = new Uint8Array(g);
  for (let i = 0; i < 4; i++) {
    g = stepConway(g, W, H, 'toroidal').next;
  }
  const pops = populations(g);
  results.push({
    name: 'Glider T-population conserved',
    passed: pops[1] === 5,
    detail: `T pop after 4 gens = ${pops[1]} (expected 5)`,
  });

  let shifted = true;
  for (let y = 0; y < H && shifted; y++) {
    for (let x = 0; x < W; x++) {
      if (g0[y * W + x] !== 0) {
        if (g[((y + 1) % H) * W + ((x + 1) % W)] !== g0[y * W + x]) {
          shifted = false;
          break;
        }
      }
    }
  }
  results.push({
    name: 'Glider translates (1,1) per 4 generations',
    passed: shifted,
    detail: shifted ? 'exact match on 30×30 torus' : 'translation mismatch',
  });

  // 4. Monotone: chain increasing, B-cluster avalanche reaches LFP within 4|G|
  let prev = seedLifeGrid('bcluster', 20, 20);
  let gen = 0;
  let lfp: number | null = null;
  let chainOk = true;
  while (gen <= 4 * 20 * 20) {
    const nxt = stepMonotone(prev, 20, 20, 'toroidal');
    for (let i = 0; i < prev.length; i++) {
      if ((prev[i] & ~nxt[i]) !== 0) {
        chainOk = false;
        break;
      }
    }
    if (!chainOk) break;
    if (gridsEqual(nxt, prev)) {
      lfp = gen;
      break;
    }
    prev = nxt;
    gen++;
  }
  results.push({
    name: 'Monotone bcluster LFP within 4|G| steps',
    passed: chainOk && lfp !== null,
    detail: lfp !== null ? `LFP reached at gen ${lfp} (bound ${4 * 20 * 20})` : 'chain/bound failure',
  });

  return results;
}
