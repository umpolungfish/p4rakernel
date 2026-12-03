// BigInt mathematical engines for Toroidal Division, Carried Torus Frames, and Horn Contraction
// Ported from organism/torus_frames_replay.py, horn_constraint_replay.py, and README.md

/** Compact display form for arbitrarily large integers. */
export function fmtBig(v: bigint, maxChars = 24): string {
  const s = v.toString();
  if (s.length <= maxChars) return s;
  return `${s.slice(0, 12)}…${s.slice(-9)} (${s.length}d)`;
}

export function bigGcd(a: bigint, b: bigint): bigint {
  let x = a < 0n ? -a : a;
  let y = b < 0n ? -b : b;
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

export function modPos(a: bigint, m: bigint): bigint {
  const r = a % m;
  return r < 0n ? r + m : r;
}

export function modInv(a: bigint, m: bigint): bigint | null {
  let t = 0n;
  let newT = 1n;
  let r = m;
  let newR = modPos(a, m);
  while (newR !== 0n) {
    const q = r / newR;
    [t, newT] = [newT, t - q * newT];
    [r, newR] = [newR, r - q * newR];
  }
  if (r > 1n) return null;
  return t < 0n ? t + m : t;
}

export function bitLength(n: bigint): number {
  if (n <= 0n) return 0;
  return n.toString(2).length;
}

export interface CosetEntry {
  coset: number;
  p: bigint;
  q: bigint;
  pqMod: bigint;
  exact: boolean;
}

export interface OddCosetWheel {
  n: bigint;
  width: number;
  m: number;
  modulus: bigint;
  nMod: bigint;
  cosets: CosetEntry[];
  smallFactor: bigint | null;
}

export function computeOddCosetWheel(n: bigint): OddCosetWheel {
  const width = bitLength(n);
  const m = Math.max(4, Math.min(16, Math.floor(width / 2)));
  const modulus = 1n << BigInt(m);
  const nMod = modPos(n, modulus);
  const cosets: CosetEntry[] = [1, 3, 5, 7].map((c) => {
    const p = BigInt(c);
    const inv = modInv(p, modulus) ?? 0n;
    const q = modPos(nMod * inv, modulus);
    const pqMod = modPos(p * q, modulus);
    return {
      coset: c,
      p,
      q,
      pqMod,
      exact: pqMod === nMod,
    };
  });

  let smallFactor: bigint | null = null;
  if (width <= 44 && n > 3n) {
    for (let d = 3n; d * d <= n && d < 200000n; d += 2n) {
      if (n % d === 0n) {
        smallFactor = d;
        break;
      }
    }
  }

  return { n, width, m, modulus, nMod, cosets, smallFactor };
}

// --- Carried Torus Frame (torus_frames_replay.py) ---

export interface TorusFrameState {
  tick: number;
  matrix: [[number, number], [number, number]];
  inverseMatrix: [[number, number], [number, number]];
  before: [[bigint, bigint], [bigint, bigint]];
  after: [[bigint, bigint], [bigint, bigint]];
  recovered: [[bigint, bigint], [bigint, bigint]];
  inverseVerified: boolean;
  normal: [bigint, bigint, bigint];
  frames: {
    name: 'horn' | 'spindle' | 'open';
    R: number;
    r: number;
    centreline: [bigint, bigint, bigint];
    outer: [bigint, bigint, bigint];
    miniature: [bigint, bigint, bigint];
    signedRadius: bigint;
    radialGcd: bigint;
  }[];
  // Continuous geometric projection (0..2pi) for 3D wireframe / cross-section canvas
  thetaA: number;
  thetaB: number;
}

export function computeCarriedTorusFrame(n: bigint, p: bigint, q: bigint, tick: number): TorusFrameState {
  const circle = (t: bigint): [bigint, bigint] => {
    const den = modPos(1n + t * t, n);
    const inv = modInv(den, n);
    if (inv === null) return [1n, 0n];
    return [modPos((1n - t * t) * inv, n), modPos(2n * t * inv, n)];
  };

  const mul = (x: [bigint, bigint], y: [bigint, bigint]): [bigint, bigint] => [
    modPos(x[0] * y[0] - x[1] * y[1], n),
    modPos(x[0] * y[1] + x[1] * y[0], n),
  ];

  const power = (x: [bigint, bigint], kInput: number): [bigint, bigint] => {
    let base: [bigint, bigint] = kInput < 0 ? [x[0], modPos(-x[1], n)] : x;
    let k = Math.abs(kInput);
    let out: [bigint, bigint] = [1n, 0n];
    while (k > 0) {
      if (k & 1) out = mul(out, base);
      base = mul(base, base);
      k = Math.floor(k / 2);
    }
    return out;
  };

  const wind = (
    z: [[bigint, bigint], [bigint, bigint]],
    m: [[number, number], [number, number]],
  ): [[bigint, bigint], [bigint, bigint]] => [
    mul(power(z[0], m[0][0]), power(z[1], m[0][1])),
    mul(power(z[0], m[1][0]), power(z[1], m[1][1])),
  ];

  const before: [[bigint, bigint], [bigint, bigint]] = [circle(p), circle(q)];
  const matrix: [[number, number], [number, number]] =
    tick % 2 === 0 ? [[-47, 256], [-9, 49]] : [[-38, 169], [-9, 40]];
  const [[a, b], [c, d]] = matrix;
  const inverseMatrix: [[number, number], [number, number]] = [[d, -b], [-c, a]];

  const after = wind(before, matrix);
  const recovered = wind(after, inverseMatrix);
  const inverseVerified =
    recovered[0][0] === before[0][0] &&
    recovered[0][1] === before[0][1] &&
    recovered[1][0] === before[1][0] &&
    recovered[1][1] === before[1][1];

  const [ca, sa] = after[0];
  const [cb, sb] = after[1];
  const normal: [bigint, bigint, bigint] = [
    modPos(ca * cb, n),
    modPos(sa * cb, n),
    sb,
  ];

  const specs: { name: 'horn' | 'spindle' | 'open'; R: number; r: number }[] = [
    { name: 'horn', R: 1, r: 1 },
    { name: 'spindle', R: 1, r: 2 },
    { name: 'open', R: 2, r: 1 },
  ];

  const frames = specs.map(({ name, R, r }) => {
    const Rb = BigInt(R);
    const rb = BigInt(r);
    const centreline: [bigint, bigint, bigint] = [modPos(Rb * ca, n), modPos(Rb * sa, n), 0n];
    const outer: [bigint, bigint, bigint] = [
      modPos(centreline[0] + rb * normal[0], n),
      modPos(centreline[1] + rb * normal[1], n),
      modPos(centreline[2] + rb * normal[2], n),
    ];
    const miniature: [bigint, bigint, bigint] = [
      modPos(centreline[0] + Rb * normal[0], n),
      modPos(centreline[1] + Rb * normal[1], n),
      modPos(centreline[2] + Rb * normal[2], n),
    ];
    const signedRadius = modPos(Rb + rb * cb, n);
    const radialGcd = bigGcd(signedRadius, n);
    return { name, R, r, centreline, outer, miniature, signedRadius, radialGcd };
  });

  const thetaA = Number(modPos(after[0][1], 10000n)) / 10000 * Math.PI * 2;
  const thetaB = Number(modPos(after[1][1], 10000n)) / 10000 * Math.PI * 2;

  return {
    tick,
    matrix,
    inverseMatrix,
    before,
    after,
    recovered,
    inverseVerified,
    normal,
    frames,
    thetaA,
    thetaB,
  };
}

// --- Horn Domain Contraction (horn_constraint_replay.py) ---

export type Trit = -1 | 0 | 1; // -1 = N (open), 0 = F (0), 1 = T (1)

export interface HornStep {
  step: number;
  action: string;
  domains: [Trit[], Trit[], Trit[], Trit[]]; // u, v, p, q (LSB first)
  ranges: [bigint, bigint][];
  forcedCount: number;
  rejected: boolean;
  probe?: { coord: number; bit: number; admitted: [boolean, boolean] };
}

export function modPow(base: bigint, exp: bigint, mod: bigint): bigint {
  let result = 1n;
  let b = modPos(base, mod);
  let e = exp;
  while (e > 0n) {
    if (e & 1n) result = (result * b) % mod;
    b = (b * b) % mod;
    e >>= 1n;
  }
  return result;
}

export function isProbablePrimeBig(n: bigint): boolean {
  if (n < 2n) return false;
  const smallPrimes = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];
  for (const p of smallPrimes) {
    if (n === p) return true;
    if (n % p === 0n) return false;
  }
  let d = n - 1n;
  let s = 0;
  while ((d & 1n) === 0n) {
    d >>= 1n;
    s++;
  }
  for (const a of smallPrimes) {
    if (a >= n) continue;
    let x = modPow(a, d, n);
    if (x === 1n || x === n - 1n) continue;
    let composite = true;
    for (let r = 1; r < s; r++) {
      x = (x * x) % n;
      if (x === n - 1n) {
        composite = false;
        break;
      }
    }
    if (composite) return false;
  }
  return true;
}

function isqrtBig(n: bigint): bigint {
  if (n < 0n) throw new Error('sqrt of negative');
  if (n < 2n) return n;
  let x = n;
  let y = (x + 1n) >> 1n;
  while (y < x) {
    x = y;
    y = (x + n / x) >> 1n;
  }
  return x;
}

function ceilRootBig(n: bigint): bigint {
  if (n <= 0n) return 0n;
  const r = isqrtBig(n);
  return r * r < n ? r + 1n : r;
}

function domainBounds(lane: Trit[]): [bigint, bigint] {
  let lo = 0n;
  let hi = 0n;
  for (let i = 0; i < lane.length; i++) {
    if (lane[i] === 1) lo |= 1n << BigInt(i);
    if (lane[i] !== 0) hi |= 1n << BigInt(i);
  }
  return [lo, hi];
}

function extremaLane(lane: Trit[], lo: bigint, hi: bigint): [bigint, bigint] | null {
  const maxVal = (1n << BigInt(lane.length)) - 1n;
  const clampedHi = hi < maxVal ? hi : maxVal;
  if (lo > clampedHi) return null;

  const memo = new Map<string, [bigint, bigint] | null>();
  const walk = (i: number, lower: boolean, upper: boolean): [bigint, bigint] | null => {
    if (i < 0) return [0n, 0n];
    const key = `${i}:${lower ? 1 : 0}:${upper ? 1 : 0}`;
    if (memo.has(key)) return memo.get(key)!;

    const lb = Number((lo >> BigInt(i)) & 1n);
    const ub = Number((clampedHi >> BigInt(i)) & 1n);
    let minOut: bigint | null = null;
    let maxOut: bigint | null = null;

    for (const bit of [0, 1]) {
      if (lane[i] !== -1 && lane[i] !== bit) continue;
      if ((lower && bit < lb) || (upper && bit > ub)) continue;
      const rest = walk(i - 1, lower && bit === lb, upper && bit === ub);
      if (rest !== null) {
        const valLo = (BigInt(bit) << BigInt(i)) + rest[0];
        const valHi = (BigInt(bit) << BigInt(i)) + rest[1];
        if (minOut === null || valLo < minOut) minOut = valLo;
        if (maxOut === null || valHi > maxOut) maxOut = valHi;
      }
    }
    const res: [bigint, bigint] | null = minOut !== null && maxOut !== null ? [minOut, maxOut] : null;
    memo.set(key, res);
    return res;
  };

  return walk(lane.length - 1, true, true);
}

export type HornDomains = [Trit[], Trit[], Trit[], Trit[]];

export function cloneHornDomains(dom: HornDomains): HornDomains {
  return [[...dom[0]], [...dom[1]], [...dom[2]], [...dom[3]]];
}

export function buildHornResidueBasis(
  n: bigint,
  resBits: number,
): [number, number, number, number][] {
  const modulus = 1 << resBits;
  const mask = modulus - 1;
  const nMod = Number(n & BigInt(mask));
  const squares: number[][] = Array.from({ length: modulus }, () => []);
  for (let v = 0; v < modulus; v++) {
    squares[(v * v) & mask].push(v);
  }
  const basis: [number, number, number, number][] = [];
  for (let u = 0; u < modulus; u++) {
    const target = (((u * u - nMod) & mask) + modulus) & mask;
    for (const v of squares[target]) {
      basis.push([u, v, (u - v) & mask, (u + v) & mask]);
    }
  }
  return basis;
}

export function contractHornDomains(
  n: bigint,
  dom: HornDomains,
  basis: [number, number, number, number][],
  resBits: number,
): {
  ok: boolean;
  ranges: [bigint, bigint][];
  newlyForced: { lane: number; bit: number; val: Trit }[];
} {
  const beforeDom = cloneHornDomains(dom);
  const ranges: [bigint, bigint][] = [
    domainBounds(dom[0]),
    domainBounds(dom[1]),
    domainBounds(dom[2]),
    domainBounds(dom[3]),
  ];

  const tighten = (i: number, lo: bigint, hi: bigint): boolean => {
    const clampedLo = lo > ranges[i][0] ? lo : ranges[i][0];
    const clampedHi = hi < ranges[i][1] ? hi : ranges[i][1];
    const r = extremaLane(dom[i], clampedLo, clampedHi);
    if (r === null) return false;
    const diff = r[0] ^ r[1];
    const firstDiff = diff === 0n ? 0 : bitLength(diff);
    for (let at = dom[i].length - 1; at >= firstDiff; at--) {
      if (dom[i][at] === -1) {
        dom[i][at] = Number((r[0] >> BigInt(at)) & 1n) as Trit;
      }
    }
    ranges[i] = r;
    return true;
  };

  let consistent = true;
  for (let iter = 0; iter < 16; iter++) {
    const beforeStr = dom.map((l) => l.join(',')).join('|');
    const supports = Array.from({ length: 4 }, () => new Uint8Array(resBits));
    let count = 0;
    for (const row of basis) {
      let ok = true;
      for (let lane = 0; lane < 4 && ok; lane++) {
        for (let b = 0; b < resBits; b++) {
          const dv = b < dom[lane].length ? dom[lane][b] : 0;
          if (dv !== -1 && dv !== ((row[lane] >> b) & 1)) {
            ok = false;
            break;
          }
        }
      }
      if (!ok) continue;
      count++;
      for (let lane = 0; lane < 4; lane++) {
        for (let b = 0; b < resBits; b++) {
          supports[lane][b] |= 1 << ((row[lane] >> b) & 1);
        }
      }
    }
    if (count === 0) {
      consistent = false;
      break;
    }
    for (let lane = 0; lane < 4; lane++) {
      for (let b = 0; b < Math.min(resBits, dom[lane].length); b++) {
        if (dom[lane][b] === -1 && (supports[lane][b] === 1 || supports[lane][b] === 2)) {
          dom[lane][b] = (supports[lane][b] - 1) as Trit;
        }
      }
    }

    if (!tighten(0, ceilRootBig(n + ranges[1][0] * ranges[1][0]), isqrtBig(n + ranges[1][1] * ranges[1][1]))) {
      consistent = false;
      break;
    }
    if (ranges[0][1] * ranges[0][1] < n) {
      consistent = false;
      break;
    }
    const vLoSq = ranges[0][0] * ranges[0][0] > n ? ranges[0][0] * ranges[0][0] - n : 0n;
    const vHiSq = ranges[0][1] * ranges[0][1] - n;
    if (!tighten(1, ceilRootBig(vLoSq), isqrtBig(vHiSq))) {
      consistent = false;
      break;
    }
    if (!tighten(0, (ranges[2][0] + ranges[3][0] + 1n) / 2n, (ranges[2][1] + ranges[3][1]) / 2n)) {
      consistent = false;
      break;
    }
    if (ranges[3][1] < ranges[2][0]) {
      consistent = false;
      break;
    }
    const diffLo = ranges[3][0] > ranges[2][1] ? ranges[3][0] - ranges[2][1] : 0n;
    if (!tighten(1, (diffLo + 1n) / 2n, (ranges[3][1] - ranges[2][0]) / 2n)) {
      consistent = false;
      break;
    }
    if (ranges[0][1] < ranges[1][0]) {
      consistent = false;
      break;
    }
    const pLo = ranges[0][0] - ranges[1][1] > 3n ? ranges[0][0] - ranges[1][1] : 3n;
    if (!tighten(2, pLo, ranges[0][1] - ranges[1][0])) {
      consistent = false;
      break;
    }
    if (!tighten(3, ranges[0][0] + ranges[1][0], ranges[0][1] + ranges[1][1])) {
      consistent = false;
      break;
    }

    const afterStr = dom.map((l) => l.join(',')).join('|');
    if (beforeStr === afterStr) break;
  }

  const newlyForced: { lane: number; bit: number; val: Trit }[] = [];
  for (let lane = 0; lane < 4; lane++) {
    for (let b = 0; b < dom[lane].length; b++) {
      if (beforeDom[lane][b] === -1 && dom[lane][b] !== -1) {
        newlyForced.push({ lane, bit: b, val: dom[lane][b] });
      }
    }
  }

  return { ok: consistent, ranges, newlyForced };
}

export function runHornContractionTrace(nInput: bigint): {
  steps: HornStep[];
  p: bigint | null;
  q: bigint | null;
  residueRows: number;
} {
  const n = nInput % 2n === 0n ? nInput + 1n : nInput;
  const bits = Math.max(4, bitLength(n));
  const laneLen = bits + 1;

  const makeOpen = (): Trit[] => Array(laneLen).fill(-1);
  const d: HornDomains = [makeOpen(), makeOpen(), makeOpen(), makeOpen()];
  d[2][0] = 1;
  d[3][0] = 1;

  const resBits = Math.min(8, bits);
  const basis = buildHornResidueBasis(n, resBits);

  const steps: HornStep[] = [];
  const countForced = (dom: HornDomains) =>
    dom.reduce((acc, l) => acc + l.filter((x) => x !== -1).length, 0);

  steps.push({
    step: 0,
    action: 'initial odd-coset domain (p, q odd)',
    domains: cloneHornDomains(d),
    ranges: [domainBounds(d[0]), domainBounds(d[1]), domainBounds(d[2]), domainBounds(d[3])],
    forcedCount: countForced(d),
    rejected: false,
  });

  let foundP: bigint | null = null;
  let foundQ: bigint | null = null;

  const stack: HornDomains[] = [cloneHornDomains(d)];
  let guard = 0;
  while (stack.length > 0 && guard < 48) {
    guard++;
    const cur = stack.pop()!;
    const { ok, ranges } = contractHornDomains(n, cur, basis, resBits);

    if (!ok) {
      steps.push({
        step: steps.length,
        action: 'horn contraction → empty domain (backtrack)',
        domains: cloneHornDomains(cur),
        ranges,
        forcedCount: countForced(cur),
        rejected: true,
      });
      continue;
    }

    if (ranges[2][0] === ranges[2][1] && ranges[3][0] === ranges[3][1]) {
      const p = ranges[2][0];
      const q = ranges[3][0];
      if (p * q === n && p > 1n && p < n) {
        foundP = p;
        foundQ = q;
        steps.push({
          step: steps.length,
          action: `exact Horn closure: ${p} × ${q} = ${n}`,
          domains: cloneHornDomains(cur),
          ranges,
          forcedCount: countForced(cur),
          rejected: false,
        });
        break;
      }
    }

    const free: [number, number][] = [];
    for (let i = 0; i < 4; i++) {
      for (let j = cur[i].length - 1; j >= 0; j--) {
        if (cur[i][j] === -1) free.push([i, j]);
      }
    }

    if (free.length === 0) {
      steps.push({
        step: steps.length,
        action: 'leaf reached without factorization',
        domains: cloneHornDomains(cur),
        ranges,
        forcedCount: countForced(cur),
        rejected: true,
      });
      continue;
    }

    const [ci, cj] = free[steps.length % Math.min(free.length, 4)];
    const trial0 = cloneHornDomains(cur);
    trial0[ci][cj] = 0;
    const ok0 = contractHornDomains(n, trial0, basis, resBits).ok;

    const trial1 = cloneHornDomains(cur);
    trial1[ci][cj] = 1;
    const ok1 = contractHornDomains(n, trial1, basis, resBits).ok;

    steps.push({
      step: steps.length,
      action: `contract + probe ${['u', 'v', 'p', 'q'][ci]}[${cj}]`,
      domains: cloneHornDomains(cur),
      ranges,
      forcedCount: countForced(cur),
      rejected: !ok0 && !ok1,
      probe: { coord: ci, bit: cj, admitted: [ok0, ok1] },
    });

    if (ok1) stack.push(trial1);
    if (ok0) stack.push(trial0);
  }

  return { steps, p: foundP, q: foundQ, residueRows: basis.length };
}

// ============================================================================
// Live 1-to-1 Incremental Factorization Engine & 64×32 3D Manifold Mapper
// ============================================================================

export type FactorFeedPhase = 'receipt' | 'lift' | 'horn' | 'y-torus' | 'factored' | 'prime';

export const Y_CONTROLLER_WORD = '⊥∋∋⊣⊣⊙∈∈≻⊙⊞≺⊤⊡';

export const Y_CONTROLLER_GLOSS: Record<number, { glyph: string; name: string }> = {
  0: { glyph: '⊥', name: 'seed N-only source tape' },
  1: { glyph: '∋', name: 'retain source bank [2]' },
  2: { glyph: '∋', name: 'retain resident bank [3,4]' },
  3: { glyph: '⊣', name: '2-adic coset split' },
  4: { glyph: '⊣', name: 'Hensel inverse lift' },
  5: { glyph: '⊙', name: 'Horn domain anchor' },
  6: { glyph: '∈', name: 'Prime-Torus norm-1 carrier' },
  7: { glyph: '∈', name: 'Stark unit norm carrier' },
  8: { glyph: '≻', name: 'Y(F) unfolding step' },
  9: { glyph: '⊙', name: 'inner-sphere split/fuse' },
  10: { glyph: '⊞', name: 'SIC Gram & product gcd' },
  11: { glyph: '≺', name: 'SIXTEEN₃ chirality fold' },
  12: { glyph: '⊤', name: 'divisor truth observed' },
  13: { glyph: '⊡', name: 'Y fixed-point reentry closure' },
};

export type ReentryOpKind = 'inc-ascent' | 'permutation-reentry' | 'conflation-return';

export interface FactorOpRecord {
  tick: number;
  phase: FactorFeedPhase;
  action: string;
  candP: string;
  candQ: string;
  remainder: string;
  gcdWitness: string;
  newlyForced: number;
  radialGcd: string;
  yCursor: number;
  reentryState: number;
  exact: boolean;
}

export interface ReceiptOpSnapshot {
  beforeFactor: string;
  factor: string;
  eliminated: boolean;
}

export interface FactorFeedState {
  W: 64;
  H: 32;
  n: bigint;
  width: number;
  isPrime: boolean;
  tick: number;
  phase: FactorFeedPhase;
  statusText: string;
  activeCoset: number; // 1, 3, 5, or 7

  // 2-adic Hensel Lift Register (pq ≡ N mod 2^k)
  liftK: number;
  liftMaxK: number;
  liftP: bigint;
  liftQ: bigint;

  // Live Horn Contraction State (u² - v² = hornTargetN)
  hornTargetN: bigint;
  hornExactMode: boolean;
  hornResBits: number;
  hornBasis: [number, number, number, number][];
  hornDomains: HornDomains;
  hornRanges: [bigint, bigint][];
  hornStack: HornDomains[];
  hornStepsRun: number;
  hornForcedCount: number;
  lastProbe: { lane: number; bit: number; admitted: [boolean, boolean] } | null;
  lastForcedBits: { lane: number; bit: number; val: Trit }[];

  // Native Y-Combinator Factoring Controller ('⊥∋∋⊣⊣⊙∈∈≻⊙⊞≺⊤⊡') & SIXTEEN_3 Reentry
  yCursor: number; // 0..13 inside Y_CONTROLLER_WORD
  yFixed: boolean;
  yUnfolds: number;
  reentryState: number; // 4-bit Belnap mask: N=1, T=2, F=4, B=8
  reentryPermuted: number;
  reentryOp: ReentryOpKind;
  reentryTfShadow: 'N' | 'T' | 'F' | 'B';
  chiralityConjugated: boolean;

  // Prime-Torus SIC Norm-1 Rotor (x² + y² ≡ z² mod N)
  torusRotor: [bigint, bigint, bigint];
  torusStage: number;
  torusBound: number;
  torusPrimes: number[];
  torusPrimeIdx: number;
  torusPendingPrime: number;
  torusPendingReps: number;
  torusNormVerified: boolean;
  torusProductResidue: bigint;

  // Stark Unit Norm Rotor (a² + tr·ab + b² ≡ 1 mod N) & Nested Square A
  starkA: bigint;
  starkB: bigint;
  starkTrace: bigint;
  starkRetained: [bigint, bigint][];
  nestedSquareA: bigint;

  // Live Algebraic Witness Registers
  candP: bigint;
  candQ: bigint;
  remainder: bigint;
  gcdWitness: bigint;

  // Carried Torus Winding Frame synced to (candP, candQ, tick)
  torusFrame: TorusFrameState;

  // Discovered factors
  foundP: bigint | null;
  foundQ: bigint | null;

  // Optional loaded receipt operations
  receiptOps: ReceiptOpSnapshot[] | null;
  receiptIdx: number;

  // Direct 64x32 3D manifold arrays (every cell maps 1-to-1 to the state above)
  grid: Uint8Array;
  body: Uint8Array;
  nodes: { id: number; parent: number; x: number; y: number; mask: number }[];
  beams: { x0: number; y0: number; x1: number; y1: number; mask: number; age: number }[];
  ripples: { x: number; y: number; colorMask: number; age: number; maxAge: number }[];
  activeTipPos: [number, number];
  lastAction: string;
  history: FactorOpRecord[];
}

// Canonical row assignments on the 64x32 torus/lattice manifold
export const FEED_ROWS = {
  N_HI: 1,          // N bits 64..127
  N_LO: 2,          // N bits 0..63
  LIFT_XOR: 5,      // (liftP * liftQ XOR N) mod 2^k
  HORN_U: 8,        // Horn u domain trits
  HORN_V: 10,       // Horn v domain trits
  HORN_P: 12,       // Horn p domain trits
  HORN_Q: 14,       // Horn q domain trits
  Y_CONTROLLER: 16, // Y-combinator glyph word (x=0..13), SIXTEEN_3 reentry (x=16..19), permuted (x=21..24), Stark unit (x=26..57)
  LIFT_P: 17,       // 2-adic lift p_k bits
  LIFT_Q: 18,       // 2-adic lift q_k bits
  CAND_HI: 20,      // candP / rotor.x high 64 bits (for >64-bit N)
  CAND_P: 21,       // rotor.x / candP low 64 bits
  CAND_Q: 22,       // rotor.y / candQ low 64 bits
  TORUS_Z: 23,      // Prime-Torus rotor.z (x² + y² ≡ z² mod N)
  REMAINDER: 24,    // SIC chord witness or exact 0 on swallow
  GCD_WITNESS: 25,  // gcd(witness, N)
  TORUS_HORN: 28,   // Carried Torus Horn (R=1,r=1) signedRadius
  TORUS_SPINDLE: 29,// Carried Torus Spindle (R=1,r=2) signedRadius
  TORUS_OPEN: 30,   // Carried Torus Open (R=2,r=1) signedRadius
} as const;

const HORN_LANE_ROWS = [FEED_ROWS.HORN_U, FEED_ROWS.HORN_V, FEED_ROWS.HORN_P, FEED_ROWS.HORN_Q] as const;

function writeBitsRow(
  grid: Uint8Array,
  W: number,
  y: number,
  val: bigint,
  numBits: number,
  hiMask = 0,
  zeroAsF = true,
) {
  const limit = Math.min(W, Math.max(0, numBits));
  for (let x = 0; x < limit; x++) {
    const bit = Number((val >> BigInt(x)) & 1n);
    if (bit === 1) {
      grid[y * W + x] = 2 | hiMask; // T
    } else if (zeroAsF) {
      grid[y * W + x] = 4 | hiMask; // F
    }
  }
}

function encodeFactorFeedManifold(state: FactorFeedState) {
  const W = state.W;
  const H = state.H;
  const grid = new Uint8Array(W * H);
  const body = new Uint8Array(W * H);

  // 1. Source Word N belt (rows 1..2)
  const loBits = Math.min(64, state.width);
  for (let x = 0; x < loBits; x++) {
    const bit = Number((state.n >> BigInt(x)) & 1n);
    const verified = x < state.liftK ? 8 : 0; // B marker once ingested by lift
    grid[FEED_ROWS.N_LO * W + x] = (bit === 1 ? 2 : 4) | verified;
  }
  if (state.width > 64) {
    const hiBits = Math.min(64, state.width - 64);
    writeBitsRow(grid, W, FEED_ROWS.N_HI, state.n >> 64n, hiBits, 0, true);
  }

  // 2. 2-Adic Lift Verification XOR row (y=5) and p_k / q_k (y=17..18)
  const modK = 1n << BigInt(state.liftK);
  const liftProd = modPos(state.liftP * state.liftQ, modK);
  const liftXor = liftProd ^ modPos(state.n, modK);
  for (let x = 0; x < Math.min(W, state.liftK); x++) {
    const errBit = Number((liftXor >> BigInt(x)) & 1n);
    grid[FEED_ROWS.LIFT_XOR * W + x] = errBit === 0 ? (2 | 8) : (4 | 8);
    if (errBit === 0 && state.phase === 'lift') {
      body[FEED_ROWS.LIFT_XOR * W + x] = 1;
    }
  }
  writeBitsRow(grid, W, FEED_ROWS.LIFT_P, state.liftP, Math.min(64, state.liftK), state.phase === 'lift' ? 8 : 0, true);
  writeBitsRow(grid, W, FEED_ROWS.LIFT_Q, state.liftQ, Math.min(64, state.liftK), state.phase === 'lift' ? 8 : 0, true);

  // 3. Horn Contraction Trit Domains [u, v, p, q] (rows 8, 10, 12, 14)
  const forcedLookup = new Set(state.lastForcedBits.map((f) => `${f.lane}:${f.bit}`));
  for (let lane = 0; lane < 4; lane++) {
    const rowY = HORN_LANE_ROWS[lane];
    const domLane = state.hornDomains[lane];
    const len = Math.min(W, domLane.length);
    for (let x = 0; x < len; x++) {
      const t = domLane[x];
      const baseMask = t === 1 ? 2 : t === 0 ? 4 : 1; // T, F, or open N
      const isProbe = state.lastProbe && state.lastProbe.lane === lane && state.lastProbe.bit === x;
      const isForced = forcedLookup.has(`${lane}:${x}`);
      const isClosed = state.phase === 'horn' && (t === 0 || t === 1);
      grid[rowY * W + x] = baseMask | (isProbe || isForced ? 8 : 0);
      if (isProbe || isForced || (state.phase === 'factored' && lane >= 2) || (isClosed && x < 12 && state.phase === 'horn')) {
        body[rowY * W + x] = 1;
      }
    }
  }

  // 3b. Y-Combinator Controller Word ('⊥∋∋⊣⊣⊙∈∈≻⊙⊞≺⊤⊡'), SIXTEEN_3 Reentry & Stark Unit (y=16)
  const glyphCount = Array.from(Y_CONTROLLER_WORD).length; // 14 glyphs
  for (let x = 0; x < glyphCount; x++) {
    const ry = FEED_ROWS.Y_CONTROLLER;
    if (x < state.yCursor) {
      grid[ry * W + x] = 2 | 8; // executed T+B
      if (x >= 8) body[ry * W + x] = 1;
    } else if (x === state.yCursor) {
      grid[ry * W + x] = (state.yFixed ? 2 : 1) | 8; // acting Y cursor N+B or T+B at ⊡
      body[ry * W + x] = 1;
    } else {
      grid[ry * W + x] = 4; // pending glyph F
    }
  }
  // SIXTEEN_3 4-bit reentry mask [N=1, T=2, F=4, B=8] at x=16..19, permuted at x=21..24
  for (let b = 0; b < 4; b++) {
    const bitSet = (state.reentryState & (1 << b)) !== 0;
    const permSet = (state.reentryPermuted & (1 << b)) !== 0;
    const conjHighlight = b === 2 && state.chiralityConjugated ? 8 : 0;
    grid[FEED_ROWS.Y_CONTROLLER * W + 16 + b] = (bitSet ? 2 : 4) | (1 << b) | conjHighlight;
    grid[FEED_ROWS.Y_CONTROLLER * W + 21 + b] = permSet ? 2 : 1;
    if (bitSet && state.phase === 'y-torus') body[FEED_ROWS.Y_CONTROLLER * W + 16 + b] = 1;
  }
  // Stark unit (a, b) projection bits at x=26..57
  for (let x = 0; x < 32; x++) {
    const sa = Number((state.starkA >> BigInt(x)) & 1n);
    const sb = Number((state.starkB >> BigInt(x)) & 1n);
    const mask = (sa ? 2 : 4) | (sb ? 8 : 0);
    grid[FEED_ROWS.Y_CONTROLLER * W + 26 + x] = mask;
  }

  // 4. Prime-Torus Rotor [x, y, z], Witness Chord/Rem & GCD (rows 20..25)
  const candWidth = Math.min(64, Math.max(4, state.width));
  if (state.width > 64) {
    writeBitsRow(grid, W, FEED_ROWS.CAND_HI, state.candP >> 64n, Math.min(64, state.width - 64), 0, false);
  }
  const exactFound = state.foundP !== null;
  writeBitsRow(grid, W, FEED_ROWS.CAND_P, state.candP, candWidth, exactFound ? 8 : 0, true);
  writeBitsRow(grid, W, FEED_ROWS.CAND_Q, state.candQ, candWidth, exactFound ? 8 : 0, true);
  writeBitsRow(
    grid,
    W,
    FEED_ROWS.TORUS_Z,
    state.torusRotor[2],
    candWidth,
    state.torusNormVerified ? 8 : 0,
    true,
  );

  if (state.remainder === 0n) {
    for (let x = 0; x < Math.min(W, Math.max(8, bitLength(state.candP))); x++) {
      grid[FEED_ROWS.REMAINDER * W + x] = 2 | 8; // Zero remainder exact swallow resonance
      body[FEED_ROWS.REMAINDER * W + x] = 1;
    }
  } else {
    const remBits = Math.min(W, Math.max(4, bitLength(state.remainder)));
    for (let x = 0; x < remBits; x++) {
      const b = Number((state.remainder >> BigInt(x)) & 1n);
      grid[FEED_ROWS.REMAINDER * W + x] = b === 1 ? (4 | 8) : 4;
      if (b === 1) body[FEED_ROWS.REMAINDER * W + x] = 1;
    }
  }

  const gcdActive = state.gcdWitness > 1n && state.gcdWitness < state.n;
  const gcdBits = Math.min(W, Math.max(2, bitLength(state.gcdWitness)));
  for (let x = 0; x < gcdBits; x++) {
    const b = Number((state.gcdWitness >> BigInt(x)) & 1n);
    if (gcdActive) {
      grid[FEED_ROWS.GCD_WITNESS * W + x] = (b === 1 ? 2 : 4) | 8;
      body[FEED_ROWS.GCD_WITNESS * W + x] = 1;
    } else {
      grid[FEED_ROWS.GCD_WITNESS * W + x] = b === 1 ? 2 : 1;
    }
  }

  // 5. Carried Torus Winding Frames signedRadius rows (28..30)
  const torusRows = [FEED_ROWS.TORUS_HORN, FEED_ROWS.TORUS_SPINDLE, FEED_ROWS.TORUS_OPEN];
  state.torusFrame.frames.forEach((fr, idx) => {
    const ry = torusRows[idx];
    const hasRadialHit = fr.radialGcd > 1n && fr.radialGcd < state.n;
    const radLen = Math.min(W, Math.max(8, Math.min(state.width, bitLength(fr.signedRadius) + 2)));
    for (let x = 0; x < radLen; x++) {
      const b = Number((fr.signedRadius >> BigInt(x)) & 1n);
      grid[ry * W + x] = (b === 1 ? 2 : 4) | (hasRadialHit ? 8 : 0);
      if (hasRadialHit) body[ry * W + x] = 1;
    }
  });

  // 6. Active acting tip position inside body
  const [tx, ty] = state.activeTipPos;
  const cTx = ((tx % W) + W) % W;
  const cTy = ((ty % H) + H) % H;
  body[cTy * W + cTx] = 1;
  grid[cTy * W + cTx] = (grid[cTy * W + cTx] || 2) | 8;

  // Build algebraic node anchors from active registers
  const nodes: { id: number; parent: number; x: number; y: number; mask: number }[] = [];
  const registerAnchors: [number, number, number][] = [
    [Math.min(63, Math.max(0, state.liftK - 1)), FEED_ROWS.N_LO, 2 | 8],
    [Math.min(63, Math.max(0, state.liftK - 1)), FEED_ROWS.LIFT_P, 2 | 8],
    [
      state.lastProbe ? Math.min(63, state.lastProbe.bit) : 0,
      state.lastProbe ? HORN_LANE_ROWS[state.lastProbe.lane] : FEED_ROWS.HORN_P,
      1 | 8,
    ],
    [Math.min(13, state.yCursor), FEED_ROWS.Y_CONTROLLER, (state.yFixed ? 2 : 1) | 8],
    [Math.min(63, Math.max(0, bitLength(state.candP) - 1)), FEED_ROWS.CAND_P, exactFound ? 2 | 8 : 4 | 8],
    [Math.min(63, Math.max(0, bitLength(state.torusRotor[2]) - 1)), FEED_ROWS.TORUS_Z, state.torusNormVerified ? 2 | 8 : 4],
    [Math.min(63, Math.max(0, bitLength(state.gcdWitness) - 1)), FEED_ROWS.GCD_WITNESS, gcdActive ? 2 | 8 : 1],
    [Number(modPos(state.torusFrame.frames[0].signedRadius, 64n)), FEED_ROWS.TORUS_HORN, 2 | 8],
  ];
  registerAnchors.forEach(([nx, ny, mask], idx) => {
    nodes.push({ id: idx, parent: idx === 0 ? 0 : idx - 1, x: nx, y: ny, mask });
  });

  state.grid = grid;
  state.body = body;
  state.nodes = nodes;
}

type TorusPoint = [bigint, bigint, bigint];

function torusCompose(a: TorusPoint, b: TorusPoint, n: bigint): TorusPoint {
  return [
    modPos(a[0] * b[0] - a[1] * b[1], n),
    modPos(a[0] * b[1] + a[1] * b[0], n),
    modPos(a[2] * b[2], n),
  ];
}

function torusPower(p: TorusPoint, exponent: bigint, n: bigint): TorusPoint {
  let a: TorusPoint = [p[0], p[1], p[2]];
  let r: TorusPoint = [1n, 0n, 1n];
  let e = exponent;
  while (e > 0n) {
    if (e & 1n) r = torusCompose(r, a, n);
    e >>= 1n;
    if (e > 0n) a = torusCompose(a, a, n);
  }
  return r;
}

function torusNormOk(p: TorusPoint, n: bigint): boolean {
  return modPos(p[0] * p[0] + p[1] * p[1], n) === modPos(p[2] * p[2], n);
}

function readPrimeTorusWitnesses(p: TorusPoint, n: bigint): {
  chord: bigint;
  sine: bigint;
  den: bigint;
  witnesses: bigint[];
} {
  const z2 = (p[2] * p[2]) % n;
  const dir0 = (p[0] * p[2]) % n;
  const dir1 = (p[1] * p[2]) % n;
  const chord = modPos(dir0 - z2, n);
  const sine = dir1;
  const chordPlus2Den = (chord + 2n * z2) % n;
  return {
    chord,
    sine,
    den: z2,
    witnesses: [chord, sine, chordPlus2Den, z2, modPos(p[0] - p[2], n)],
  };
}

function starkMultiply(
  x: [bigint, bigint],
  y: [bigint, bigint],
  n: bigint,
  tr: bigint,
): [bigint, bigint] {
  const [a, b] = x;
  const [c, d] = y;
  return [modPos(a * c - b * d, n), modPos(a * d + b * c + tr * b * d, n)];
}

function starkPower(x: [bigint, bigint], exp: bigint, n: bigint, tr: bigint): [bigint, bigint] {
  let base: [bigint, bigint] = x;
  let out: [bigint, bigint] = [1n, 0n];
  let k = exp;
  while (k > 0n) {
    if (k & 1n) out = starkMultiply(out, base, n, tr);
    k >>= 1n;
    if (k > 0n) base = starkMultiply(base, base, n, tr);
  }
  return out;
}

function nextTorusPrime(primes: number[], primeIndex: number): { prime: number; nextIndex: number } {
  if (primeIndex < primes.length) {
    return { prime: primes[primeIndex], nextIndex: primeIndex + 1 };
  }
  let c = primes.length === 0 ? 2 : primes[primes.length - 1] === 2 ? 3 : primes[primes.length - 1] + 2;
  while (true) {
    let ok = true;
    for (let i = 0; i < primes.length; i++) {
      const p = primes[i];
      if (p * p > c) break;
      if (c % p === 0) {
        ok = false;
        break;
      }
    }
    if (ok) {
      primes.push(c);
      return { prime: c, nextIndex: primeIndex + 1 };
    }
    c += 2;
  }
}

function stepLogicalReentry(a: number): {
  before: number;
  permuted: number;
  after: number;
  op: ReentryOpKind;
  tfShadow: 'N' | 'T' | 'F' | 'B';
  conjugated: boolean;
} {
  const permuted = ((a & 5) << 1) | ((a & 10) >> 1);
  let after = a;
  let op: ReentryOpKind = 'inc-ascent';
  if (a === 15) {
    after = 15 ^ (((a & 1) << 3) | ((a & 2) << 1) | ((a & 4) >> 1) | ((a & 8) >> 3));
    op = 'conflation-return';
  } else {
    for (const bit of [1, 2, 4, 8]) {
      if ((a & bit) === 0) {
        after = a | bit;
        break;
      }
    }
    op = after === permuted ? 'permutation-reentry' : 'inc-ascent';
  }
  const tfShadow = (['N', 'T', 'F', 'B'] as const)[(after >> 1) & 3];
  const conjugated = (a & 4) !== (after & 4);
  return { before: a, permuted, after, op, tfShadow, conjugated };
}

function makeInitialHornState(n: bigint): {
  hornTargetN: bigint;
  hornExactMode: boolean;
  hornResBits: number;
  hornBasis: [number, number, number, number][];
  hornDomains: HornDomains;
  hornRanges: [bigint, bigint][];
  hornStack: HornDomains[];
  hornForcedCount: number;
} {
  const width = bitLength(n);
  const hornExactMode = width <= 40;
  const hornTargetN = hornExactMode ? n : modPos(n, 1n << 32n) | 1n;
  const targetBits = Math.max(4, bitLength(hornTargetN));
  const laneLen = Math.min(64, targetBits + 1);
  const makeOpen = (): Trit[] => Array(laneLen).fill(-1);
  const d: HornDomains = [makeOpen(), makeOpen(), makeOpen(), makeOpen()];
  d[2][0] = 1;
  d[3][0] = 1;

  const hornResBits = Math.min(9, targetBits);
  const hornBasis = buildHornResidueBasis(hornTargetN, hornResBits);
  const initContract = contractHornDomains(hornTargetN, d, hornBasis, hornResBits);
  const hornStack: HornDomains[] = initContract.ok ? [cloneHornDomains(d)] : [];
  const hornForcedCount = d.reduce((acc, l) => acc + l.filter((v) => v !== -1).length, 0);

  return {
    hornTargetN,
    hornExactMode,
    hornResBits,
    hornBasis,
    hornDomains: d,
    hornRanges: initContract.ranges,
    hornStack,
    hornForcedCount,
  };
}

export function createFactorFeedState(
  nInput: bigint,
  task?: {
    source_word?: string;
    operations?: { before_factor?: string; factor?: string; eliminated?: boolean | string }[];
    result?: { p?: string; q?: string };
  },
  activeCoset = 3,
): FactorFeedState {
  let n = nInput < 15n ? 15n : nInput;
  if (n % 2n === 0n) n += 1n;
  const width = bitLength(n);
  const isPrime = isProbablePrimeBig(n);
  const liftMaxK = Math.max(4, Math.min(28, width));
  const cBig = BigInt([1, 3, 5, 7].includes(activeCoset) ? activeCoset : 3);
  const mod8 = 8n;
  const inv0 = modInv(cBig, mod8) ?? 1n;
  const q0 = modPos(n * inv0, mod8);

  const hornInit = makeInitialHornState(n);
  const receiptOps: ReceiptOpSnapshot[] | null =
    task?.operations && task.operations.length > 0
      ? task.operations.map((op) => ({
          beforeFactor: op.before_factor ?? '1',
          factor: op.factor ?? '3',
          eliminated: Boolean(op.eliminated),
        }))
      : null;

  // Prime-Torus SIC initial rotor: square of (-1 + 4i) / sqrt(17) -> [-15, -8, 17] mod N
  const initRotor: TorusPoint = [modPos(n - 15n, n), modPos(n - 8n, n), 17n % n];
  const initBound = Math.max(32, Math.min(4096, width * width));
  const starkTrace = BigInt(Math.max(1, width - 1));
  const initNestedA = ceilRootBig(n);

  const initRemainder = modPos(n, cBig === 1n ? 3n : cBig);
  const initCandP = cBig === 1n ? 3n : cBig;
  const initCandQ = n / initCandP;
  const torusFrame = computeCarriedTorusFrame(n, cBig, q0, 0);

  const state: FactorFeedState = {
    W: 64,
    H: 32,
    n,
    width,
    isPrime,
    tick: 0,
    phase: receiptOps ? 'receipt' : 'lift',
    statusText: receiptOps
      ? `Replaying ${receiptOps.length} recorded factor operations on N`
      : `Y-controller ⊥→⊣ seeded coset p₀=${cBig}, q₀=${q0} (mod 8) · ${isPrime ? 'prime witness' : 'native reentry ready'}`,
    activeCoset: Number(cBig),
    liftK: 3,
    liftMaxK,
    liftP: cBig,
    liftQ: q0,
    hornTargetN: hornInit.hornTargetN,
    hornExactMode: hornInit.hornExactMode,
    hornResBits: hornInit.hornResBits,
    hornBasis: hornInit.hornBasis,
    hornDomains: hornInit.hornDomains,
    hornRanges: hornInit.hornRanges,
    hornStack: hornInit.hornStack,
    hornStepsRun: 0,
    hornForcedCount: hornInit.hornForcedCount,
    lastProbe: null,
    lastForcedBits: [],
    yCursor: receiptOps ? 8 : 3,
    yFixed: false,
    yUnfolds: 0,
    reentryState: 0,
    reentryPermuted: 0,
    reentryOp: 'inc-ascent',
    reentryTfShadow: 'N',
    chiralityConjugated: false,
    torusRotor: initRotor,
    torusStage: 0,
    torusBound: initBound,
    torusPrimes: [2],
    torusPrimeIdx: 0,
    torusPendingPrime: 2,
    torusPendingReps: 0,
    torusNormVerified: torusNormOk(initRotor, n),
    torusProductResidue: 1n,
    starkA: 0n,
    starkB: 1n,
    starkTrace,
    starkRetained: [[0n, 1n]],
    nestedSquareA: initNestedA,
    candP: initCandP,
    candQ: initCandQ,
    remainder: initRemainder,
    gcdWitness: bigGcd(initCandP, n),
    torusFrame,
    foundP: null,
    foundQ: null,
    receiptOps,
    receiptIdx: 0,
    grid: new Uint8Array(64 * 32),
    body: new Uint8Array(64 * 32),
    nodes: [],
    beams: [],
    ripples: [],
    activeTipPos: [3, FEED_ROWS.Y_CONTROLLER],
    lastAction: `Init Y-controller '${Y_CONTROLLER_WORD}' · 2-adic lift p≡${cBig} (mod 8) · Horn (${hornInit.hornBasis.length} rows)`,
    history: [],
  };

  encodeFactorFeedManifold(state);
  return state;
}

function recordFactorHit(
  next: FactorFeedState,
  factor: bigint,
  sourceLabel: string,
  tipX: number,
  tipY: number,
) {
  const other = next.n / factor;
  const p = factor <= other ? factor : other;
  const q = factor <= other ? other : factor;
  next.foundP = p;
  next.foundQ = q;
  next.candP = p;
  next.candQ = q;
  next.remainder = 0n;
  next.gcdWitness = p;
  next.yCursor = 13; // ⊡ Y-combinator fixed-point reentry closure
  next.yFixed = true;
  next.phase = 'factored';
  next.statusText = `⊡ Y-FIXED POINT: ${p.toString()} × ${q.toString()} = ${next.n.toString()}`;
  next.lastAction = `${sourceLabel} → ⊤⊡ closure: ${p.toString()} × ${q.toString()}`;
  next.torusFrame = computeCarriedTorusFrame(next.n, p, q, next.tick);
  next.activeTipPos = [Math.min(63, Math.max(0, bitLength(p) - 1)), FEED_ROWS.CAND_P];
  next.beams.push({
    x0: tipX,
    y0: tipY,
    x1: next.activeTipPos[0],
    y1: FEED_ROWS.REMAINDER,
    mask: 2 | 8,
    age: 0,
  });
  next.beams.push({
    x0: 13,
    y0: FEED_ROWS.Y_CONTROLLER,
    x1: next.activeTipPos[0],
    y1: FEED_ROWS.CAND_P,
    mask: 2 | 8,
    age: 0,
  });
  next.ripples.push({
    x: next.activeTipPos[0],
    y: FEED_ROWS.REMAINDER,
    colorMask: 2 | 8,
    age: 0,
    maxAge: 10,
  });
}

function ageVisualFx(next: FactorFeedState) {
  next.beams = next.beams
    .map((b) => ({ ...b, age: b.age + 1 }))
    .filter((b) => b.age < 5);
  next.ripples = next.ripples
    .map((r) => ({ ...r, age: r.age + 1 }))
    .filter((r) => r.age < r.maxAge);
}

export function stepFactorFeed(prev: FactorFeedState): FactorFeedState {
  if (prev.phase === 'factored' || prev.phase === 'prime') {
    const idle: FactorFeedState = {
      ...prev,
      beams: prev.beams.map((b) => ({ ...b, age: b.age + 1 })).filter((b) => b.age < 5),
      ripples: prev.ripples.map((r) => ({ ...r, age: r.age + 1 })).filter((r) => r.age < r.maxAge),
    };
    encodeFactorFeedManifold(idle);
    return idle;
  }

  const next: FactorFeedState = {
    ...prev,
    tick: prev.tick + 1,
    hornDomains: cloneHornDomains(prev.hornDomains),
    hornRanges: prev.hornRanges.map((r) => [r[0], r[1]]),
    hornStack: prev.hornStack.map(cloneHornDomains),
    torusRotor: [prev.torusRotor[0], prev.torusRotor[1], prev.torusRotor[2]],
    torusPrimes: [...prev.torusPrimes],
    starkRetained: prev.starkRetained.slice(-16),
    beams: [...prev.beams],
    ripples: [...prev.ripples],
    history: [...prev.history],
    lastForcedBits: [],
  };
  ageVisualFx(next);

  const prevTip = prev.activeTipPos;

  // --- Mode A: Loaded return.json FactorOperation Replay ---
  if (next.phase === 'receipt' && next.receiptOps && next.receiptOps.length > 0) {
    const op = next.receiptOps[next.receiptIdx % next.receiptOps.length];
    const parsed = /^\d+$/.test(op.factor) ? BigInt(op.factor) : 3n;
    const cand = parsed > 1n ? parsed : 3n;
    next.candP = cand;
    next.candQ = next.n / cand;
    next.remainder = modPos(next.n, cand);
    next.gcdWitness = bigGcd(cand, next.n);
    next.torusFrame = computeCarriedTorusFrame(next.n, cand, next.candQ, next.tick);

    const tipX = Math.min(63, Math.max(0, bitLength(cand) - 1));
    next.activeTipPos = [tipX, FEED_ROWS.CAND_P];
    next.beams.push({
      x0: prevTip[0],
      y0: prevTip[1],
      x1: tipX,
      y1: FEED_ROWS.CAND_P,
      mask: next.remainder === 0n ? 2 | 8 : 4 | 8,
      age: 0,
    });
    next.ripples.push({
      x: tipX,
      y: FEED_ROWS.REMAINDER,
      colorMask: next.remainder === 0n ? 2 | 8 : 4,
      age: 0,
      maxAge: 7,
    });

    if (next.gcdWitness > 1n && next.gcdWitness < next.n) {
      recordFactorHit(next, next.gcdWitness, `Receipt op #${next.receiptIdx + 1}`, tipX, FEED_ROWS.CAND_P);
    } else {
      next.lastAction = `Receipt op #${next.receiptIdx + 1}: cand=${cand} → rem=${next.remainder}`;
      next.statusText = `Replaying op #${next.receiptIdx + 1}/${next.receiptOps.length} (${op.eliminated ? 'eliminated' : 'admitted'})`;
      next.receiptIdx = (next.receiptIdx + 1) % next.receiptOps.length;
    }

    next.history = [
      {
        tick: next.tick,
        phase: next.phase,
        action: next.lastAction,
        candP: next.candP.toString(),
        candQ: next.candQ.toString(),
        remainder: next.remainder.toString(),
        gcdWitness: next.gcdWitness.toString(),
        newlyForced: 0,
        radialGcd: next.torusFrame.frames[0].radialGcd.toString(),
        yCursor: next.yCursor,
        reentryState: next.reentryState,
        exact: next.foundP !== null,
      },
      ...next.history.slice(0, 23),
    ];
    encodeFactorFeedManifold(next);
    return next;
  }

  // --- Phase 1: 2-Adic Hensel Lifting (pq ≡ N mod 2^k) ---
  if (next.phase === 'lift') {
    const bitIdx = next.liftK;
    const nextK = next.liftK + 1;
    const modNext = 1n << BigInt(nextK);
    const pBit = (next.activeCoset === 5 || next.activeCoset === 7) && bitIdx % 2 === 1 ? 1n : 0n;
    const candLiftP = next.liftP | (pBit << BigInt(bitIdx));
    const invP = modInv(candLiftP, modNext) ?? 1n;
    const candLiftQ = modPos(next.n * invP, modNext);

    next.liftK = nextK;
    next.liftP = candLiftP;
    next.liftQ = candLiftQ;
    next.yCursor = nextK < 6 ? 4 : 5;

    const testDiv = candLiftP > 1n && candLiftP < next.n ? candLiftP : BigInt(2 * next.tick + 1);
    const gTest = testDiv > 1n && testDiv < next.n ? bigGcd(testDiv, next.n) : 1n;
    const qOddTest = candLiftQ > 1n && candLiftQ < next.n ? bigGcd(candLiftQ, next.n) : 1n;

    next.candP = testDiv;
    next.candQ = next.n / (testDiv > 1n ? testDiv : 3n);
    next.remainder = modPos(next.n, testDiv > 1n ? testDiv : 3n);
    next.gcdWitness = gTest > 1n ? gTest : qOddTest;
    next.torusFrame = computeCarriedTorusFrame(next.n, candLiftP, candLiftQ, next.tick);

    const tipX = Math.min(63, bitIdx);
    next.activeTipPos = [tipX, FEED_ROWS.LIFT_XOR];
    next.beams.push({
      x0: tipX,
      y0: FEED_ROWS.N_LO,
      x1: tipX,
      y1: FEED_ROWS.LIFT_XOR,
      mask: 2 | 8,
      age: 0,
    });
    next.ripples.push({
      x: tipX,
      y: FEED_ROWS.LIFT_XOR,
      colorMask: 2 | 8,
      age: 0,
      maxAge: 6,
    });

    if (gTest > 1n && gTest < next.n) {
      recordFactorHit(next, gTest, `2-adic lift bit ${bitIdx}`, tipX, FEED_ROWS.LIFT_XOR);
    } else if (qOddTest > 1n && qOddTest < next.n) {
      recordFactorHit(next, qOddTest, `2-adic inverse bit ${bitIdx}`, tipX, FEED_ROWS.LIFT_XOR);
    } else {
      const checkRadial = next.torusFrame.frames.find((f) => f.radialGcd > 1n && f.radialGcd < next.n);
      if (checkRadial) {
        recordFactorHit(next, checkRadial.radialGcd, `Carried torus ${checkRadial.name} radial GCD`, tipX, FEED_ROWS.TORUS_HORN);
      } else {
        next.lastAction = `Hensel lift mod 2^${nextK}: p_${nextK}=${candLiftP} · q_${nextK}=${candLiftQ}`;
        if (nextK >= Math.min(10, next.liftMaxK)) {
          next.phase = 'horn';
          next.yCursor = 5; // ⊙ Horn domain anchor
          next.statusText = `2-adic lift mod 2^${nextK} → ⊙ Horn contraction + NestedSquare (u²-v²=N)`;
        } else {
          next.statusText = `Ingesting bit ${bitIdx}/${Math.min(10, next.liftMaxK)} via 2-adic lift pq ≡ N mod 2^${nextK}`;
        }
      }
    }

    next.history = [
      {
        tick: next.tick,
        phase: next.phase,
        action: next.lastAction,
        candP: next.candP.toString(),
        candQ: next.candQ.toString(),
        remainder: next.remainder.toString(),
        gcdWitness: next.gcdWitness.toString(),
        newlyForced: 0,
        radialGcd: next.torusFrame.frames[0].radialGcd.toString(),
        yCursor: next.yCursor,
        reentryState: next.reentryState,
        exact: next.foundP !== null,
      },
      ...next.history.slice(0, 23),
    ];
    encodeFactorFeedManifold(next);
    return next;
  }

  // --- Phase 2: Horn Contraction (u² - v² = N) + FullyNestedFactorMachine Step ---
  if (next.phase === 'horn') {
    const maxHornSteps = next.hornExactMode ? 64 : 14;
    if (next.hornStack.length > 0 && next.hornStepsRun < maxHornSteps) {
      const cur = next.hornStack.pop()!;
      const { ok, ranges, newlyForced } = contractHornDomains(
        next.hornTargetN,
        cur,
        next.hornBasis,
        next.hornResBits,
      );
      next.hornDomains = cloneHornDomains(cur);
      next.hornRanges = ranges;
      next.hornStepsRun += 1;
      next.hornForcedCount = cur.reduce((acc, l) => acc + l.filter((x) => x !== -1).length, 0);
      next.lastForcedBits = newlyForced;
      next.yCursor = 5;

      // Also check FullyNestedFactorMachine.stepNat(N, a) advancing upward from ceil(sqrt(N))
      const aNested = next.nestedSquareA;
      next.nestedSquareA = aNested + 1n;
      const deltaNested = aNested * aNested - next.n;
      let nestedHit: bigint | null = null;
      if (deltaNested >= 0n) {
        const bNested = isqrtBig(deltaNested);
        if (bNested * bNested === deltaNested) {
          const pNested = aNested - bNested;
          if (pNested > 1n && pNested < next.n && next.n % pNested === 0n) {
            nestedHit = pNested;
          }
        }
      }

      const pApprox = ranges[2][0] > 1n ? ranges[2][0] : 3n;
      const qApprox = ranges[3][0] > 1n ? ranges[3][0] : 3n;
      next.candP = pApprox;
      next.candQ = qApprox;
      next.remainder = modPos(next.n, pApprox);
      const gP = pApprox > 1n && pApprox < next.n ? bigGcd(pApprox, next.n) : 1n;
      const gQ = qApprox > 1n && qApprox < next.n ? bigGcd(qApprox, next.n) : 1n;
      next.gcdWitness = nestedHit ?? (gP > 1n ? gP : gQ);
      next.torusFrame = computeCarriedTorusFrame(next.n, pApprox, qApprox, next.tick);

      if (nestedHit) {
        recordFactorHit(next, nestedHit, `FullyNestedFactorMachine a=${aNested}`, Math.min(63, bitLength(aNested) - 1), FEED_ROWS.HORN_U);
      } else if (!ok) {
        next.lastProbe = null;
        next.lastAction = `Horn branch #${next.hornStepsRun}: contradiction (empty domain → backtrack)`;
        next.statusText = next.lastAction;
        next.ripples.push({
          x: prevTip[0],
          y: prevTip[1],
          colorMask: 4 | 8,
          age: 0,
          maxAge: 7,
        });
      } else if (next.gcdWitness > 1n && next.gcdWitness < next.n) {
        recordFactorHit(next, next.gcdWitness, `Horn contraction step #${next.hornStepsRun}`, prevTip[0], FEED_ROWS.HORN_P);
      } else if (ranges[2][0] === ranges[2][1] && ranges[3][0] === ranges[3][1] && ranges[2][0] * ranges[3][0] === next.n && ranges[2][0] > 1n) {
        recordFactorHit(next, ranges[2][0], `Exact Horn closure`, 0, FEED_ROWS.HORN_P);
      } else {
        const free: [number, number][] = [];
        for (let i = 0; i < 4; i++) {
          for (let j = cur[i].length - 1; j >= 0; j--) {
            if (cur[i][j] === -1) free.push([i, j]);
          }
        }

        if (free.length > 0) {
          const [ci, cj] = free[next.hornStepsRun % Math.min(free.length, 4)];
          const trial0 = cloneHornDomains(cur);
          trial0[ci][cj] = 0;
          const ok0 = contractHornDomains(next.hornTargetN, trial0, next.hornBasis, next.hornResBits).ok;

          const trial1 = cloneHornDomains(cur);
          trial1[ci][cj] = 1;
          const ok1 = contractHornDomains(next.hornTargetN, trial1, next.hornBasis, next.hornResBits).ok;

          if (ok1) next.hornStack.push(trial1);
          if (ok0) next.hornStack.push(trial0);

          next.lastProbe = { lane: ci, bit: cj, admitted: [ok0, ok1] };
          const laneName = ['u', 'v', 'p', 'q'][ci];
          const probeX = Math.min(63, cj);
          const probeY = HORN_LANE_ROWS[ci];
          next.activeTipPos = [probeX, probeY];
          next.beams.push({
            x0: prevTip[0],
            y0: prevTip[1],
            x1: probeX,
            y1: probeY,
            mask: ok0 || ok1 ? (2 | 8) : (4 | 8),
            age: 0,
          });
          next.ripples.push({
            x: probeX,
            y: probeY,
            colorMask: ok0 || ok1 ? 8 : 4,
            age: 0,
            maxAge: 6,
          });
          next.lastAction = `Horn probe ${laneName}[${cj}] → (${ok0 ? '0✓' : '0✗'}, ${ok1 ? '1✓' : '1✗'}) · ${newlyForced.length} forced`;
          next.statusText = `${next.hornExactMode ? 'Exact' : '32-bit 2-adic'} Horn: ${next.hornForcedCount} fixed · Nested a=${fmtBig(aNested, 10)}`;
        } else {
          next.lastAction = `Horn leaf reached (${ranges[2][0]} × ${ranges[3][0]})`;
          next.statusText = next.lastAction;
        }
      }

      next.history = [
        {
          tick: next.tick,
          phase: next.phase,
          action: next.lastAction,
          candP: next.candP.toString(),
          candQ: next.candQ.toString(),
          remainder: next.remainder.toString(),
          gcdWitness: next.gcdWitness.toString(),
          newlyForced: newlyForced.length,
          radialGcd: next.torusFrame.frames[0].radialGcd.toString(),
          yCursor: next.yCursor,
          reentryState: next.reentryState,
          exact: next.foundP !== null,
        },
        ...next.history.slice(0, 23),
      ];
      encodeFactorFeedManifold(next);
      return next;
    }

    if (next.isPrime) {
      next.phase = 'prime';
      next.yCursor = 12;
      next.gcdWitness = 1n;
      next.remainder = 1n;
      next.statusText = `Miller-Rabin Certified Prime: ${next.n.toString()} has no non-trivial divisors.`;
      next.lastAction = `Prime witness verified (Miller-Rabin bases 2..37)`;
      encodeFactorFeedManifold(next);
      return next;
    }

    next.phase = 'y-torus';
    next.yCursor = 8; // ≻ active Y-unfolding step
    next.statusText = `Horn narrowed → entering ≻ Y-Combinator Reentry × Prime-Torus SIC Rotor`;
  }

  // --- Phase 3: Native Y-Combinator Fixed-Point Reentry (⊡) × Prime-Torus SIC Rotor × Stark Unit Norm ---
  // Strictly N-only (no Pollard-Rho / Brent / MPQS / ECM).
  const reentry = stepLogicalReentry(next.reentryState);
  next.reentryState = reentry.after;
  next.reentryPermuted = reentry.permuted;
  next.reentryOp = reentry.op;
  next.reentryTfShadow = reentry.tfShadow;
  next.chiralityConjugated = reentry.conjugated;
  next.yUnfolds += 1;
  next.yCursor = 8; // active opcode ≻ while searching

  if (reentry.conjugated) {
    next.torusRotor[1] = modPos(next.n - next.torusRotor[1], next.n);
  }

  // Advance Prime-Torus SIC Norm-1 Rotor (prime_torus_sic.rs) & Stark Unit Norm (run_factor.py)
  const batchSteps = next.yUnfolds <= 6 ? 1 : next.width <= 48 ? 8 : 32;
  let foundFactor: bigint | null = null;
  let hitOrigin = '';
  let lastWitnesses = readPrimeTorusWitnesses(next.torusRotor, next.n);

  for (let s = 0; s < batchSteps; s++) {
    // 1. Nested Square upward step (FullyNestedFactorMachine.lean)
    const aCur = next.nestedSquareA;
    next.nestedSquareA = aCur + 1n;
    const dNest = aCur * aCur - next.n;
    if (dNest >= 0n) {
      const bNest = isqrtBig(dNest);
      if (bNest * bNest === dNest && aCur - bNest > 1n && next.n % (aCur - bNest) === 0n) {
        foundFactor = aCur - bNest;
        hitOrigin = `Y-unfold #${next.yUnfolds} NestedSquare a=${aCur}`;
        break;
      }
    }

    // 2. Prime-Torus SIC prime-power braid step
    if (next.torusPendingReps === 0) {
      const { prime, nextIndex } = nextTorusPrime(next.torusPrimes, next.torusPrimeIdx);
      next.torusPrimeIdx = nextIndex;
      if (prime > next.torusBound) {
        const readTerm = readPrimeTorusWitnesses(next.torusRotor, next.n);
        for (const w of readTerm.witnesses) {
          const g = bigGcd(w, next.n);
          if (g > 1n && g < next.n) {
            foundFactor = g;
            hitOrigin = `Prime-Torus stage ${next.torusStage} terminal SIC witness`;
            break;
          }
        }
        if (foundFactor) break;

        next.torusStage += 1;
        next.torusBound = Math.min(131072, next.torusBound * 2);
        next.torusPrimeIdx = 0;
        next.torusPendingReps = 0;
        const t = BigInt(4 + next.torusStage);
        const sq = t * t;
        next.torusRotor = [
          modPos(1n - sq, next.n),
          modPos(2n * t, next.n),
          modPos(sq + 1n, next.n),
        ];
        if ((next.reentryState & 4) !== 0) {
          next.torusRotor[1] = modPos(next.n - next.torusRotor[1], next.n);
        }
        continue;
      }
      let v = prime;
      let reps = 1;
      while (v <= Math.floor(next.torusBound / prime)) {
        v *= prime;
        reps += 1;
      }
      next.torusPendingPrime = prime;
      next.torusPendingReps = reps;
    }

    const pBig = BigInt(next.torusPendingPrime);
    next.torusRotor = torusPower(next.torusRotor, pBig, next.n);
    next.torusPendingReps -= 1;
    next.torusNormVerified = torusNormOk(next.torusRotor, next.n);

    // 3. Stark Unit Norm Rotor advance in tandem
    const starkOp = starkPower([0n, 1n], pBig, next.n, next.starkTrace);
    const starkAfter = starkMultiply([next.starkA, next.starkB], starkOp, next.n, next.starkTrace);
    next.starkA = starkAfter[0];
    next.starkB = starkAfter[1];

    // Retained Stark unit norm differences & direct SIC witness GCDs
    lastWitnesses = readPrimeTorusWitnesses(next.torusRotor, next.n);
    const starkEps = next.starkB;
    const starkQuad = modPos(2n * next.starkA + next.starkTrace * next.starkB - 2n, next.n);
    const candidateWitnesses = [...lastWitnesses.witnesses, starkEps, starkQuad];

    for (const [oa, ob] of next.starkRetained.slice(-8)) {
      const da = modPos(next.starkA - oa, next.n);
      const db = modPos(next.starkB - ob, next.n);
      const normDiff = modPos(da * da + next.starkTrace * da * db + db * db, next.n);
      if (normDiff !== 0n) {
        candidateWitnesses.push(normDiff);
      }
    }
    next.starkRetained.push([next.starkA, next.starkB]);
    if (next.starkRetained.length > 24) {
      next.starkRetained.shift();
    }

    // Batch accumulate nonzero product residue & test prefix split on hit
    for (const w of candidateWitnesses) {
      if (w !== 0n) {
        const gDirect = bigGcd(w, next.n);
        if (gDirect > 1n && gDirect < next.n) {
          foundFactor = gDirect;
          hitOrigin = `Prime-Torus p=${next.torusPendingPrime} (stage ${next.torusStage}) SIC/Stark witness`;
          break;
        }
        next.torusProductResidue = (next.torusProductResidue * w) % next.n;
      }
    }
    if (foundFactor) break;

    const gBatch = bigGcd(next.torusProductResidue, next.n);
    if (gBatch > 1n && gBatch < next.n) {
      foundFactor = gBatch;
      hitOrigin = `Prime-Torus product_residue p=${next.torusPendingPrime}`;
      break;
    }
    if (gBatch === next.n) {
      next.torusProductResidue = 1n;
    }
  }

  // Native-view-reentry conjugate midpoint view for Carried Torus Frame
  const rx = next.torusRotor[0] > 1n ? next.torusRotor[0] : 3n;
  const ry = next.torusRotor[1] > 1n ? next.torusRotor[1] : 3n;
  next.candP = rx;
  next.candQ = ry;
  next.remainder = lastWitnesses.chord;
  next.gcdWitness = foundFactor ?? bigGcd(lastWitnesses.chord, next.n);
  next.torusFrame = computeCarriedTorusFrame(next.n, rx, ry, next.tick);

  const witnessTipX = Math.min(63, Math.max(0, bitLength(lastWitnesses.chord) - 1));
  next.activeTipPos = [witnessTipX, FEED_ROWS.TORUS_Z];
  next.beams.push({
    x0: 8,
    y0: FEED_ROWS.Y_CONTROLLER,
    x1: witnessTipX,
    y1: FEED_ROWS.TORUS_Z,
    mask: foundFactor ? 2 | 8 : (reentry.conjugated ? 4 | 8 : 1 | 8),
    age: 0,
  });

  const radialHit = next.torusFrame.frames.find((fr) => fr.radialGcd > 1n && fr.radialGcd < next.n);
  if (foundFactor) {
    recordFactorHit(next, foundFactor, hitOrigin, witnessTipX, FEED_ROWS.GCD_WITNESS);
  } else if (radialHit) {
    recordFactorHit(
      next,
      radialHit.radialGcd,
      `Carried Torus ${radialHit.name} radial GCD`,
      witnessTipX,
      FEED_ROWS.TORUS_HORN,
    );
  } else {
    next.lastAction = `≻ Y#${next.yUnfolds} [${reentry.op}→${reentry.after.toString(16).toUpperCase()}] p=${next.torusPendingPrime} (stg ${next.torusStage}) · norm=${next.torusNormVerified ? '1' : '0'}`;
    next.statusText = `Y(F) #${next.yUnfolds} · Prime-Torus p=${next.torusPendingPrime}/${next.torusBound} · Stark(${fmtBig(next.starkA, 8)},${fmtBig(next.starkB, 8)}) · TF=${reentry.tfShadow}`;
    next.ripples.push({
      x: witnessTipX,
      y: FEED_ROWS.REMAINDER,
      colorMask: reentry.conjugated ? 4 | 8 : 1 | 8,
      age: 0,
      maxAge: 6,
    });
  }

  next.history = [
    {
      tick: next.tick,
      phase: next.phase,
      action: next.lastAction,
      candP: next.candP.toString(),
      candQ: next.candQ.toString(),
      remainder: next.remainder.toString(),
      gcdWitness: next.gcdWitness.toString(),
      newlyForced: 0,
      radialGcd: next.torusFrame.frames[0].radialGcd.toString(),
      yCursor: next.yCursor,
      reentryState: next.reentryState,
      exact: next.foundP !== null,
    },
    ...next.history.slice(0, 23),
  ];
  encodeFactorFeedManifold(next);
  return next;
}

export function probeCellInFactorFeed(prev: FactorFeedState, x: number, y: number): FactorFeedState {
  const next: FactorFeedState = {
    ...prev,
    tick: prev.tick + 1,
    hornDomains: cloneHornDomains(prev.hornDomains),
    hornRanges: prev.hornRanges.map((r) => [r[0], r[1]]),
    hornStack: prev.hornStack.map(cloneHornDomains),
    beams: [...prev.beams],
    ripples: [...prev.ripples],
    history: [...prev.history],
    lastForcedBits: [],
  };
  ageVisualFx(next);

  const laneIdx = HORN_LANE_ROWS.indexOf(y as (typeof HORN_LANE_ROWS)[number]);
  if (laneIdx !== -1 && x < next.hornDomains[laneIdx].length) {
    const curTrit = next.hornDomains[laneIdx][x];
    const nextTrit: Trit = curTrit === -1 ? 1 : curTrit === 1 ? 0 : -1;
    next.hornDomains[laneIdx][x] = nextTrit;
    const { ok, ranges, newlyForced } = contractHornDomains(
      next.hornTargetN,
      next.hornDomains,
      next.hornBasis,
      next.hornResBits,
    );
    next.hornRanges = ranges;
    next.hornForcedCount = next.hornDomains.reduce((acc, l) => acc + l.filter((t) => t !== -1).length, 0);
    next.lastForcedBits = newlyForced;
    next.lastProbe = { lane: laneIdx, bit: x, admitted: [ok, ok] };
    next.activeTipPos = [x, y];
    next.beams.push({
      x0: prev.activeTipPos[0],
      y0: prev.activeTipPos[1],
      x1: x,
      y1: y,
      mask: ok ? 2 | 8 : 4 | 8,
      age: 0,
    });
    next.ripples.push({ x, y, colorMask: ok ? 2 | 8 : 4 | 8, age: 0, maxAge: 8 });

    const laneName = ['u', 'v', 'p', 'q'][laneIdx];
    const tritLabel = nextTrit === -1 ? 'open(N)' : String(nextTrit);
    if (!ok) {
      next.lastAction = `Manual probe ${laneName}[${x}] = ${tritLabel} → contradiction!`;
      next.statusText = next.lastAction;
    } else {
      if (next.hornStack.length === 0) next.hornStack.push(cloneHornDomains(next.hornDomains));
      const pCand = ranges[2][0] > 1n ? ranges[2][0] : 3n;
      const g = pCand < next.n ? bigGcd(pCand, next.n) : 1n;
      if (g > 1n && g < next.n) {
        recordFactorHit(next, g, `Manual Horn probe ${laneName}[${x}]`, x, y);
      } else {
        next.lastAction = `Manual probe ${laneName}[${x}] = ${tritLabel} · contracted ${newlyForced.length} bits`;
        next.statusText = next.lastAction;
      }
    }
    encodeFactorFeedManifold(next);
    return next;
  }

  // Clicking Y_CONTROLLER (y=16) triggers a SIXTEEN_3 logical reentry step & conjugates rotor chirality
  if (y === FEED_ROWS.Y_CONTROLLER) {
    const reentry = stepLogicalReentry(next.reentryState);
    next.reentryState = reentry.after;
    next.reentryPermuted = reentry.permuted;
    next.reentryOp = reentry.op;
    next.reentryTfShadow = reentry.tfShadow;
    next.chiralityConjugated = reentry.conjugated;
    if (reentry.conjugated) {
      next.torusRotor[1] = modPos(next.n - next.torusRotor[1], next.n);
    }
    const wRead = readPrimeTorusWitnesses(next.torusRotor, next.n);
    const hit = wRead.witnesses.map((w) => bigGcd(w, next.n)).find((g) => g > 1n && g < next.n);
    next.activeTipPos = [x, FEED_ROWS.Y_CONTROLLER];
    next.beams.push({
      x0: x,
      y0: FEED_ROWS.Y_CONTROLLER,
      x1: Math.min(63, Math.max(0, bitLength(wRead.chord) - 1)),
      y1: FEED_ROWS.TORUS_Z,
      mask: reentry.conjugated ? 4 | 8 : 2 | 8,
      age: 0,
    });
    next.ripples.push({ x, y: FEED_ROWS.Y_CONTROLLER, colorMask: 1 | 8, age: 0, maxAge: 8 });
    if (hit) {
      recordFactorHit(next, hit, `Manual Y-reentry (${reentry.op})`, x, y);
    } else {
      next.lastAction = `Manual Y-reentry ${reentry.op}: ${reentry.before.toString(16).toUpperCase()} → ${reentry.after.toString(16).toUpperCase()}${reentry.conjugated ? ' (B4 chirality flip)' : ''}`;
      next.statusText = next.lastAction;
    }
    encodeFactorFeedManifold(next);
    return next;
  }

  // Clicking candidate P / rotor X row (y=21) or Lift P row (y=17) toggles bit x and tests real divisibility
  if (y === FEED_ROWS.CAND_P || y === FEED_ROWS.LIFT_P || y === FEED_ROWS.TORUS_Z) {
    const bitMask = 1n << BigInt(Math.max(1, x)); // keep bit 0 odd
    const toggled = (next.candP ^ bitMask) | 1n;
    const cand = toggled > 1n && toggled < next.n ? toggled : 3n;
    next.candP = cand;
    next.candQ = next.n / cand;
    next.remainder = modPos(next.n, cand);
    next.gcdWitness = bigGcd(cand, next.n);
    next.torusFrame = computeCarriedTorusFrame(next.n, cand, next.candQ, next.tick);
    next.activeTipPos = [x, y];
    next.beams.push({
      x0: x,
      y0: y,
      x1: x,
      y1: FEED_ROWS.REMAINDER,
      mask: next.gcdWitness > 1n ? 2 | 8 : 4 | 8,
      age: 0,
    });
    next.ripples.push({ x, y: FEED_ROWS.REMAINDER, colorMask: next.gcdWitness > 1n ? 2 | 8 : 4, age: 0, maxAge: 8 });
    if (next.gcdWitness > 1n && next.gcdWitness < next.n) {
      recordFactorHit(next, next.gcdWitness, `Bit-flip probe p^2^${x}`, x, y);
    } else {
      next.lastAction = `Bit-flip probe candP bit ${x}: p=${cand} → rem=${next.remainder}, gcd=${next.gcdWitness}`;
      next.statusText = next.lastAction;
    }
    encodeFactorFeedManifold(next);
    return next;
  }

  // Clicking source word N or any other row triggers 1 forward factorization step focused there
  const stepped = stepFactorFeed(next);
  stepped.beams.push({
    x0: x,
    y0: y,
    x1: stepped.activeTipPos[0],
    y1: stepped.activeTipPos[1],
    mask: 8,
    age: 0,
  });
  encodeFactorFeedManifold(stepped);
  return stepped;
}

export function describeFactorFeedCell(state: FactorFeedState, x: number, y: number): { label: string; detail?: string } {
  const bitVal = (v: bigint, bit: number) => Number((v >> BigInt(bit)) & 1n);
  if (y === FEED_ROWS.N_LO) {
    return {
      label: `N[${x}] = ${bitVal(state.n, x)}`,
      detail: x < state.liftK ? `ingested into 2^${state.liftK} lift` : 'pending source pellet',
    };
  }
  if (y === FEED_ROWS.N_HI) {
    return {
      label: `N[${64 + x}] = ${bitVal(state.n, 64 + x)}`,
      detail: 'high 64-bit source word',
    };
  }
  if (y === FEED_ROWS.LIFT_XOR) {
    return {
      label: `2-adic verify[${x}]`,
      detail: `(p_${state.liftK}·q_${state.liftK} ⊕ N) bit ${x}`,
    };
  }
  const laneIdx = HORN_LANE_ROWS.indexOf(y as (typeof HORN_LANE_ROWS)[number]);
  if (laneIdx !== -1) {
    const name = ['u', 'v', 'p', 'q'][laneIdx];
    const t = state.hornDomains[laneIdx][x];
    return {
      label: `Horn ${name}[${x}] = ${t === undefined ? '-' : t === -1 ? 'N (open)' : t}`,
      detail: 'Click to toggle & contract domain',
    };
  }
  if (y === FEED_ROWS.Y_CONTROLLER) {
    if (x < 14) {
      const info = Y_CONTROLLER_GLOSS[x];
      return {
        label: `Y-glyph[${x}] ${info?.glyph ?? ''}`,
        detail: `${info?.name ?? 'controller'} (${x === state.yCursor ? 'ACTIVE' : x < state.yCursor ? 'executed' : 'pending'})`,
      };
    }
    if (x >= 16 && x < 20) {
      const atom = ['N', 'T', 'F', 'B'][x - 16];
      const on = (state.reentryState & (1 << (x - 16))) !== 0;
      return {
        label: `SIXTEEN₃ reentry[${atom}] = ${on ? '1' : '0'}`,
        detail: 'Click to step Inc/P1/C reentry',
      };
    }
    if (x >= 21 && x < 25) {
      const atom = ['N', 'T', 'F', 'B'][x - 21];
      return {
        label: `Permuted[${atom}]`,
        detail: `TF shadow=${state.reentryTfShadow}`,
      };
    }
    if (x >= 26 && x < 58) {
      const b = x - 26;
      return {
        label: `Stark unit[${b}]`,
        detail: `a[${b}]=${bitVal(state.starkA, b)}, b[${b}]=${bitVal(state.starkB, b)}`,
      };
    }
  }
  if (y === FEED_ROWS.LIFT_P) return { label: `p_k[${x}] = ${bitVal(state.liftP, x)}`, detail: `2-adic lift mod 2^${state.liftK}` };
  if (y === FEED_ROWS.LIFT_Q) return { label: `q_k[${x}] = ${bitVal(state.liftQ, x)}`, detail: `N·p_k⁻¹ mod 2^${state.liftK}` };
  if (y === FEED_ROWS.CAND_P) return { label: `rotor.x / candP[${x}] = ${bitVal(state.candP, x)}`, detail: 'Prime-Torus x (click bit to flip & test)' };
  if (y === FEED_ROWS.CAND_Q) return { label: `rotor.y / candQ[${x}] = ${bitVal(state.candQ, x)}`, detail: 'Prime-Torus y (chirality-coupled)' };
  if (y === FEED_ROWS.TORUS_Z) return { label: `rotor.z[${x}] = ${bitVal(state.torusRotor[2], x)}`, detail: `x²+y²≡z² mod N (${state.torusNormVerified ? 'norm=1' : 'drift'})` };
  if (y === FEED_ROWS.REMAINDER) {
    return {
      label: `SIC chord[${x}] = ${bitVal(state.remainder, x)}`,
      detail: state.remainder === 0n ? 'EXACT ZERO SWALLOW' : `chord = ${state.remainder.toString().slice(0, 18)}`,
    };
  }
  if (y === FEED_ROWS.GCD_WITNESS) {
    return { label: `gcd[${x}] = ${bitVal(state.gcdWitness, x)}`, detail: `gcd = ${state.gcdWitness.toString()}` };
  }
  if (y === FEED_ROWS.TORUS_HORN) return { label: `Horn(1,1) rad[${x}]`, detail: `gcd=${state.torusFrame.frames[0].radialGcd}` };
  if (y === FEED_ROWS.TORUS_SPINDLE) return { label: `Spindle(1,2) rad[${x}]`, detail: `gcd=${state.torusFrame.frames[1].radialGcd}` };
  if (y === FEED_ROWS.TORUS_OPEN) return { label: `Open(2,1) rad[${x}]`, detail: `gcd=${state.torusFrame.frames[2].radialGcd}` };
  return { label: `Manifold (${x}, ${y})`, detail: 'unmapped gap separator' };
}

