import {
  FDEPair,
  TRANSFORMATION_OPS,
  fdeLabel,
  joinI,
  leF,
  leI,
  leT,
  maskToSetString,
  negFour,
} from './sixteen3';
import { OrganismNode, OrganismReturn, synthesizeOrganismRun } from './organismReceipt';
import { bigGcd } from './torusHornEngine';

export type ConstructionKind =
  | 'trilattice-reentry'
  | 'ca-rule-synthesis'
  | 'prime-torus-sic'
  | 'source-braid-horn';

export interface ActiveProgramOp {
  opId: number; // 0..6 from TRANSFORMATION_OPS
  operand: number; // 0..15
}

export interface CaRuleGenome {
  name: string;
  birthCounts: [number[], number[], number[], number[]]; // N, T, F, B birth neighbor counts
  surviveCounts: [number[], number[], number[], number[]];
  coupleBfromT: boolean;
  coupleFfromN: boolean;
  retentive: boolean;
}

export interface PrimeTorusState {
  point: [number, number, number]; // mod pMod
  modulus: number;
  primeIdx: number;
  reentryMask: number;
  amplitudes: [number, number][]; // 4 complex pairs
  conjugations: number;
}

export interface HornExploreState {
  targetN: number;
  u: number;
  v: number;
  cursor: number;
  lastAdmitted: boolean;
}

export interface OperationEvent {
  tick: number;
  kind: ConstructionKind;
  tipId: number;
  tipPos: [number, number];
  targetPos: [number, number];
  expression: string;
  inputA: number;
  inputB: number;
  outputMask: number;
  change: FDEPair;
  novelty: FDEPair;
  fidelity: FDEPair;
  judgment: FDEPair;
  effect: string;
  mutated: boolean;
}

export interface DiscoveredConstruction {
  id: string;
  tick: number;
  kind: ConstructionKind;
  title: string;
  signature: string;
  detail: string;
  mask: number;
  program?: ActiveProgramOp[];
  caRule?: CaRuleGenome;
  torusPoint?: [number, number, number];
}

export interface ExplorerState {
  W: number;
  H: number;
  tick: number;
  autonomous: boolean;
  lockedKind: ConstructionKind | null;
  curiosity: number; // 0.1 .. 1.0
  activeKind: ConstructionKind;
  grid: Uint8Array;
  body: Uint8Array;
  nodes: { id: number; parent: number; x: number; y: number; mask: number; attention: FDEPair; bornTick: number }[];
  frontier: number[];
  activeTipId: number;
  seenMasks: Set<number>;
  seenSignatures: Set<string>;
  stagnation: number;
  molts: number;

  // Per-construction live internal machinery
  program: ActiveProgramOp[];
  caRule: CaRuleGenome;
  torus: PrimeTorusState;
  horn: HornExploreState;
  clockCells: FDEPair[];

  // Live outputs directly produced by operations
  recentEvents: OperationEvent[];
  discoveries: DiscoveredConstruction[];
  ripples: { x: number; y: number; colorMask: number; age: number; maxAge: number }[];
  beams: { x0: number; y0: number; x1: number; y1: number; mask: number; age: number }[];
  lastDeltaCells: number;
}

const SMALL_PRIMES = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73];
const SEMIPRIMES = [143, 221, 323, 437, 667, 899, 1147, 1517, 2021, 3233, 4087, 5183, 7387, 10403];
const KINDS: ConstructionKind[] = [
  'trilattice-reentry',
  'ca-rule-synthesis',
  'prime-torus-sic',
  'source-braid-horn',
];

const NB8: [number, number][] = [
  [-1, -1], [-1, 0], [-1, 1],
  [0, -1],           [0, 1],
  [1, -1],  [1, 0],  [1, 1],
];

function evalProgram(program: ActiveProgramOp[], x: number): number {
  let acc = x & 15;
  for (const step of program) {
    const op = TRANSFORMATION_OPS[step.opId] ?? TRANSFORMATION_OPS[0];
    acc = op.fn(acc, step.operand);
  }
  return acc & 15;
}

function analyzeProgram16(program: ActiveProgramOp[]): {
  table: number[];
  fixedPoints: number[];
  monotoneI: boolean;
  monotoneT: boolean;
  monotoneF: boolean;
  attractorMasks: number;
} {
  const table = Array.from({ length: 16 }, (_, s) => evalProgram(program, s));
  const fixedPoints: number[] = [];
  let attractorMasks = 0;
  for (let s = 0; s < 16; s++) {
    if (table[s] === s) {
      fixedPoints.push(s);
      attractorMasks |= s;
    }
  }
  let monotoneI = true;
  let monotoneT = true;
  let monotoneF = true;
  for (let a = 0; a < 16; a++) {
    for (let b = 0; b < 16; b++) {
      if (leI(a, b) && !leI(table[a], table[b])) monotoneI = false;
      if (leT(a, b) && !leT(table[a], table[b])) monotoneT = false;
      if (leF(a, b) && !leF(table[a], table[b])) monotoneF = false;
    }
  }
  return { table, fixedPoints, monotoneI, monotoneT, monotoneF, attractorMasks };
}

function formatProgram(program: ActiveProgramOp[]): string {
  return program
    .map((p) => {
      const op = TRANSFORMATION_OPS[p.opId] ?? TRANSFORMATION_OPS[0];
      return op.id === 6 ? `¬` : `${op.symbol}(${maskToSetString(p.operand)})`;
    })
    .join(' ∘ ');
}

function stepGridWithCaGenome(
  grid: Uint8Array,
  body: Uint8Array,
  W: number,
  H: number,
  rule: CaRuleGenome,
): { next: Uint8Array; changedCells: number } {
  const next = new Uint8Array(W * H);
  let changedCells = 0;

  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const idx = y * W + x;
      const cur = grid[idx];
      const counts = [0, 0, 0, 0];
      for (let k = 0; k < 8; k++) {
        const nx = (x + NB8[k][1] + W) % W;
        const ny = (y + NB8[k][0] + H) % H;
        const nVal = grid[ny * W + nx];
        if (nVal & 1) counts[0]++;
        if (nVal & 2) counts[1]++;
        if (nVal & 4) counts[2]++;
        if (nVal & 8) counts[3]++;
      }

      let ns = rule.retentive && body[idx] ? cur : 0;
      for (let b = 0; b < 4; b++) {
        const bit = 1 << b;
        const alive = (cur & bit) !== 0;
        const c = counts[b];
        if (alive) {
          if (rule.surviveCounts[b].includes(c)) ns |= bit;
        } else {
          if (rule.birthCounts[b].includes(c)) ns |= bit;
        }
      }
      if (rule.coupleBfromT && counts[1] >= 3) ns |= 8;
      if (rule.coupleFfromN && counts[0] >= 3) ns |= 4;
      next[idx] = ns;
      if (ns !== cur) changedCells++;
    }
  }
  return { next, changedCells };
}

function mutateCaGenome(_prev: CaRuleGenome, tick: number): CaRuleGenome {
  const birthChoices = [[3], [2, 3], [3, 6], [2], [1, 3], [3, 4]];
  const surviveChoices = [[2, 3], [1, 2, 3], [2, 3, 4], [3, 4], [0, 2, 3]];
  const pick = <T,>(arr: T[], salt: number): T =>
    arr[(Math.floor(Math.random() * arr.length) + tick + salt) % arr.length];

  const b: [number[], number[], number[], number[]] = [
    pick(birthChoices, 1),
    pick(birthChoices, 2),
    pick(birthChoices, 3),
    pick(birthChoices, 4),
  ];
  const s: [number[], number[], number[], number[]] = [
    pick(surviveChoices, 5),
    pick(surviveChoices, 6),
    pick(surviveChoices, 7),
    pick(surviveChoices, 8),
  ];
  return {
    name: `B${b[1].join('')}/S${s[1].join('')}+${b[3].join('')}`,
    birthCounts: b,
    surviveCounts: s,
    coupleBfromT: (tick + Math.floor(Math.random() * 3)) % 2 === 0,
    coupleFfromN: (tick + Math.floor(Math.random() * 5)) % 3 === 0,
    retentive: Math.random() < 0.45,
  };
}

function pickNearestFreeCell(
  body: Uint8Array,
  W: number,
  H: number,
  px: number,
  py: number,
): [number, number] {
  for (let r = 1; r <= 8; r++) {
    const candidates: [number, number][] = [];
    for (let dy = -r; dy <= r; dy++) {
      for (let dx = -r; dx <= r; dx++) {
        if (Math.max(Math.abs(dx), Math.abs(dy)) !== r) continue;
        const nx = (px + dx + W) % W;
        const ny = (py + dy + H) % H;
        if (!body[ny * W + nx]) {
          candidates.push([nx, ny]);
        }
      }
    }
    if (candidates.length > 0) {
      return candidates[Math.floor(Math.random() * candidates.length)];
    }
  }
  return [(px + 1) % W, py];
}

export function createExplorerState(W = 88, H = 52): ExplorerState {
  const grid = new Uint8Array(W * H);
  const body = new Uint8Array(W * H);
  const cx = Math.floor(W / 2);
  const cy = Math.floor(H / 2);
  grid[cy * W + cx] = 8; // enclosing B
  body[cy * W + cx] = 1;

  // Seed a subtle ambient T-glider
  const glider: [number, number][] = [[0, 1], [1, 2], [2, 0], [2, 1], [2, 2]];
  for (const [dy, dx] of glider) {
    grid[((10 + dy) % H) * W + ((12 + dx) % W)] = 2;
  }

  return {
    W,
    H,
    tick: 0,
    autonomous: true,
    lockedKind: null,
    curiosity: 0.65,
    activeKind: 'trilattice-reentry',
    grid,
    body,
    nodes: [
      { id: 0, parent: 0, x: cx, y: cy, mask: 8, attention: [1, 1], bornTick: 0 },
    ],
    frontier: [0],
    activeTipId: 0,
    seenMasks: new Set([8]),
    seenSignatures: new Set(),
    stagnation: 0,
    molts: 0,
    program: [
      { opId: 2, operand: 2 }, // join_t(T)
      { opId: 6, operand: 0 }, // neg
      { opId: 0, operand: 8 }, // join_i(B)
    ],
    caRule: {
      name: 'B3/S23+couple',
      birthCounts: [[3], [3], [3], [3]],
      surviveCounts: [[2, 3], [2, 3], [2, 3], [2, 3]],
      coupleBfromT: true,
      coupleFfromN: false,
      retentive: false,
    },
    torus: {
      point: [128, 135, 17], // (-15, -8, 17) mod 143
      modulus: 143,
      primeIdx: 0,
      reentryMask: 8,
      amplitudes: [[1, 0], [0, 1], [1, 0], [1, 0]],
      conjugations: 0,
    },
    horn: {
      targetN: 10403,
      u: 103,
      v: 1,
      cursor: 0,
      lastAdmitted: false,
    },
    clockCells: Array.from({ length: 64 }, (_, i): FDEPair =>
      i === 0 ? [1, 1] : i % 8 === 0 ? [1, 0] : [0, 0],
    ),
    recentEvents: [],
    discoveries: [],
    ripples: [],
    beams: [],
    lastDeltaCells: 0,
  };
}

export function stepExplorer(prev: ExplorerState): ExplorerState {
  const { W, H } = prev;
  const tick = prev.tick + 1;
  const grid = new Uint8Array(prev.grid);
  const body = new Uint8Array(prev.body);
  const nodes = [...prev.nodes];
  let frontier = [...prev.frontier];
  const seenMasks = new Set(prev.seenMasks);
  const seenSignatures = new Set(prev.seenSignatures);
  let stagnation = prev.stagnation;
  let molts = prev.molts;
  let activeKind = prev.lockedKind ?? prev.activeKind;
  let program = prev.program.map((p) => ({ ...p }));
  let caRule = { ...prev.caRule };
  const torus: PrimeTorusState = {
    ...prev.torus,
    point: [...prev.torus.point] as [number, number, number],
    amplitudes: prev.torus.amplitudes.map((a) => [...a] as [number, number]),
  };
  const horn: HornExploreState = { ...prev.horn };
  const clockCells = prev.clockCells.map((c): FDEPair => [c[0], c[1]]);

  // 1. Select frontier tip (preferring T-supported or B-contradictory)
  const tipId = frontier[tick % frontier.length] ?? 0;
  const tipNode = nodes[tipId] ?? nodes[0];

  // 2. Step the underlying CA grid with the organism's *currently synthesized* CA genome
  const { next: caStepped, changedCells } = stepGridWithCaGenome(grid, body, W, H, caRule);
  grid.set(caStepped);

  // 3. Autonomous exploration switch if stagnant or curiosity triggers
  let mutated = false;
  if (prev.autonomous && !prev.lockedKind) {
    if (stagnation >= 5 || Math.random() < prev.curiosity * 0.14) {
      const idx = (KINDS.indexOf(activeKind) + 1 + Math.floor(Math.random() * 2)) % KINDS.length;
      activeKind = KINDS[idx];
      stagnation = 0;
      mutated = true;
    }
  }

  // 4. Execute the actual construction operation & write its direct output into the grid
  let inputA = tipNode.mask;
  let inputB = 0;
  let outputMask = tipNode.mask;
  let expression = '';
  let effect = '';
  let targetPos: [number, number] = [tipNode.x, tipNode.y];
  let fidelityEv: FDEPair = [1, 0];
  let discovery: DiscoveredConstruction | null = null;

  if (activeKind === 'trilattice-reentry') {
    // Mutate or extend program if curiosity/stagnation
    if (mutated || Math.random() < prev.curiosity * 0.45) {
      const slot = tick % program.length;
      program[slot] = {
        opId: Math.floor(Math.random() * TRANSFORMATION_OPS.length),
        operand: Math.floor(Math.random() * 16),
      };
      mutated = true;
    }

    const opStep = program[tick % program.length];
    const op = TRANSFORMATION_OPS[opStep.opId] ?? TRANSFORMATION_OPS[0];
    inputA = tipNode.mask;
    inputB = opStep.operand;
    outputMask = op.fn(inputA, inputB);
    expression = `${op.name}(${maskToSetString(inputA)}, ${maskToSetString(inputB)}) = ${maskToSetString(outputMask)}`;

    // Directly evaluate all 16 states of the current composed program
    const analysis = analyzeProgram16(program);
    targetPos = pickNearestFreeCell(body, W, H, tipNode.x, tipNode.y);

    // Stamp the 4x4 fixed-point / evaluation crystal around targetPos!
    const stampOriginX = (targetPos[0] - 1 + W) % W;
    const stampOriginY = (targetPos[1] - 1 + H) % H;
    for (let s = 0; s < 16; s++) {
      const gx = (stampOriginX + (s % 4) + W) % W;
      const gy = (stampOriginY + Math.floor(s / 4) + H) % H;
      if (!body[gy * W + gx]) {
        grid[gy * W + gx] = analysis.table[s];
      }
    }
    grid[targetPos[1] * W + targetPos[0]] = outputMask;

    const sig = `fp:${analysis.fixedPoints.join(',')}|m:${analysis.monotoneI ? 1 : 0}${analysis.monotoneT ? 1 : 0}${analysis.monotoneF ? 1 : 0}`;
    if (!seenSignatures.has(sig) && analysis.fixedPoints.length > 0) {
      seenSignatures.add(sig);
      discovery = {
        id: `trilattice-${tick}`,
        tick,
        kind: 'trilattice-reentry',
        title: `${analysis.fixedPoints.length} Fixed Points · ${analysis.monotoneI ? '≤ᵢ-mono' : 'non-mono'}`,
        signature: sig,
        detail: `${formatProgram(program)} → FP {${analysis.fixedPoints.map((x) => x.toString(16)).join(',')}}`,
        mask: analysis.attractorMasks || outputMask,
        program: program.map((p) => ({ ...p })),
      };
    }

    fidelityEv = analysis.monotoneI ? [1, 0] : [1, 1]; // non-monotone gives dialetheic B evidence
    effect = `wrote 4×4 truth-table crystal @ (${targetPos[0]},${targetPos[1]})`;
  } else if (activeKind === 'ca-rule-synthesis') {
    // Evaluate current CA genome's real spatial delta; mutate rule if frozen or curious
    if (mutated || changedCells < 4 || Math.random() < prev.curiosity * 0.32) {
      caRule = mutateCaGenome(caRule, tick);
      mutated = true;
    }

    targetPos = pickNearestFreeCell(body, W, H, tipNode.x, tipNode.y);
    inputA = grid[tipNode.y * W + tipNode.x];
    inputB = ((tick * 3 + 5) & 15) || 6; // e.g. {T,F}=6 or {N,T,B}=11
    outputMask = joinI(inputA, inputB);

    // Inject a live 3x3 asymmetric motif directly built from outputMask & negFour(outputMask)
    const motifOffsets: [number, number, number][] = [
      [0, -1, outputMask],
      [1, 0, negFour(outputMask)],
      [-1, 1, outputMask & 10 ? outputMask : 2],
      [0, 1, outputMask],
      [1, 1, outputMask | 8],
    ];
    for (const [dx, dy, val] of motifOffsets) {
      const gx = (targetPos[0] + dx + W) % W;
      const gy = (targetPos[1] + dy + H) % H;
      if (!body[gy * W + gx]) {
        grid[gy * W + gx] = val;
      }
    }

    expression = `CA[${caRule.name}] seed ${maskToSetString(outputMask)} (Δ=${changedCells} cells)`;
    const sig = `ca:${caRule.name}:${caRule.coupleBfromT}:${caRule.retentive}`;
    if (!seenSignatures.has(sig) && changedCells >= 12) {
      seenSignatures.add(sig);
      discovery = {
        id: `ca-${tick}`,
        tick,
        kind: 'ca-rule-synthesis',
        title: `CA Law ${caRule.name}`,
        signature: sig,
        detail: `Δ=${changedCells} cells/tick · B←T:${caRule.coupleBfromT ? 'on' : 'off'} · retentive:${caRule.retentive ? 'yes' : 'no'}`,
        mask: outputMask,
        caRule: { ...caRule },
      };
    }

    fidelityEv = changedCells > 0 ? [1, 0] : [0, 1];
    effect = `seeded 5-cell ${maskToSetString(outputMask)} motif under ${caRule.name}`;
  } else if (activeKind === 'prime-torus-sic') {
    // Advance Pythagorean prime torus point (mod N): (x,y,z) with x²+y²≡z² (mod N)
    const p = SMALL_PRIMES[torus.primeIdx % SMALL_PRIMES.length];
    const m = torus.modulus;
    const [x, y, z] = torus.point;
    // Compose with primitive triple (3, 4, 5) or (5, 12, 13) scaled by prime p
    const bx = (p * 3) % m;
    const by = (p * 4) % m;
    const bz = (p * 5) % m;
    const nx = ((x * bx - y * by) % m + m) % m;
    const ny = ((x * by + y * bx) % m + m) % m;
    const nz = (z * bz) % m;

    // Logical reentry permutation (swap bits 0<->1, 2<->3) and conjugation check
    const rBefore = torus.reentryMask;
    const perm = ((rBefore & 1) << 1) | ((rBefore & 2) >> 1) | ((rBefore & 4) << 1) | ((rBefore & 8) >> 1);
    const rAfter = rBefore === 15 ? 8 : perm ^ (1 << (tick % 4));
    const conjugated = Boolean(rBefore & 4) !== Boolean(rAfter & 4);
    const finalY = conjugated ? (m - ny) % m : ny;

    torus.point = [nx, finalY, nz];
    torus.primeIdx = (torus.primeIdx + 1) % SMALL_PRIMES.length;
    torus.reentryMask = rAfter;
    if (conjugated) torus.conjugations += 1;

    // Map torus coordinates directly onto spatial ray & 4 SIC quadrant masks around tip!
    const angle = (nx / m) * Math.PI * 2;
    const rad = 3 + (nz % 6);
    targetPos = [
      (tipNode.x + Math.round(Math.cos(angle) * rad) + W) % W,
      (tipNode.y + Math.round(Math.sin(angle) * rad) + H) % H,
    ];
    inputA = rBefore;
    inputB = (nx & 15) || 1;
    outputMask = rAfter;

    // Paint the 3 torus frames (horn, spindle, sphere) along the ray!
    for (let step = 1; step <= 3; step++) {
      const rx = (tipNode.x + Math.round(Math.cos(angle) * step * 2) + W) % W;
      const ry = (tipNode.y + Math.round(Math.sin(angle) * step * 2) + H) % H;
      const cellMask = (step === 1 ? 8 : step === 2 ? 2 : 1) | (conjugated ? 4 : 0);
      if (!body[ry * W + rx]) {
        grid[ry * W + rx] = cellMask;
      }
    }

    const g = Number(bigGcd(BigInt(nx + finalY + 1), BigInt(m)));
    expression = `Torus(${nx},${finalY},${nz}) mod ${m} · re-entry ${maskToSetString(rBefore)}→${maskToSetString(rAfter)}`;
    const sig = `torus:${m}:${nx % 16}:${rAfter}`;
    if (!seenSignatures.has(sig) && (g > 1 && g < m || conjugated)) {
      seenSignatures.add(sig);
      discovery = {
        id: `torus-${tick}`,
        tick,
        kind: 'prime-torus-sic',
        title: g > 1 && g < m ? `Torus GCD Witness ${g} | ${m}` : `SIC Conjugation Flip (${maskToSetString(rAfter)})`,
        signature: sig,
        detail: `point=(${nx},${finalY},${nz}) · prime=${p} · conjugations=${torus.conjugations}`,
        mask: outputMask,
        torusPoint: [nx, finalY, nz],
      };
    }

    if (tick % 18 === 0) {
      torus.modulus = SEMIPRIMES[(tick / 18) % SEMIPRIMES.length];
      torus.point = [torus.modulus - 15, torus.modulus - 8, 17];
    }

    fidelityEv = conjugated ? [1, 1] : [1, 0];
    effect = conjugated
      ? `F-rail conjugated ray @ θ=${Math.round((angle * 180) / Math.PI)}°`
      : `projected 3-frame ray @ θ=${Math.round((angle * 180) / Math.PI)}°`;
  } else {
    // source-braid-horn: live u^2 - v^2 = N probing & trit wave emission
    const n = horn.targetN;
    const minU = Math.ceil(Math.sqrt(n));
    if (horn.u < minU || horn.cursor > 28) {
      horn.targetN = SEMIPRIMES[(tick + Math.floor(Math.random() * SEMIPRIMES.length)) % SEMIPRIMES.length];
      horn.u = Math.ceil(Math.sqrt(horn.targetN));
      horn.v = 0;
      horn.cursor = 0;
    }

    const u = horn.u + horn.cursor;
    const diff = u * u - n;
    const vCand = Math.floor(Math.sqrt(Math.max(0, diff)));
    const exact = diff >= 0 && vCand * vCand === diff && u - vCand > 1;
    horn.v = vCand;
    horn.cursor += 1;
    horn.lastAdmitted = exact;

    targetPos = pickNearestFreeCell(body, W, H, tipNode.x, tipNode.y);
    inputA = u & 15;
    inputB = vCand & 15;
    outputMask = exact ? 8 | 2 : ((u ^ vCand) & 1) ? 2 | 1 : 4 | 1; // {T,B} on hit, {N,T} or {N,F} on probe

    // Write the binary trit ribbon of u and v into the grid horizontally from targetPos
    for (let bit = 0; bit < 10; bit++) {
      const gx = (targetPos[0] + bit + W) % W;
      const gy = targetPos[1];
      const uBit = (u >> bit) & 1;
      const vBit = (vCand >> bit) & 1;
      const cellMask = (uBit ? 2 : 4) | (vBit ? 8 : 1);
      if (!body[gy * W + gx]) {
        grid[gy * W + gx] = cellMask;
      }
    }

    if (exact) {
      const p = u - vCand;
      const q = u + vCand;
      expression = `HornClosure: ${u}² - ${vCand}² = ${n} ⇒ ${p} × ${q}`;
      const sig = `horn:${n}=${p}x${q}`;
      if (!seenSignatures.has(sig)) {
        seenSignatures.add(sig);
        discovery = {
          id: `horn-${tick}`,
          tick,
          kind: 'source-braid-horn',
          title: `Horn Closure ${p} × ${q} = ${n}`,
          signature: sig,
          detail: `u=${u}, v=${vCand} found in ${horn.cursor} Fermat-Horn steps`,
          mask: 10,
        };
      }
      // Advance to a fresh semiprime after closure
      horn.cursor = 999;
      fidelityEv = [1, 1];
      effect = `EXACT Horn closure ${p}×${q}, emitted {T,B} ribbon`;
    } else {
      expression = `HornProbe u=${u}: u²-N=${diff} (v≈${vCand})`;
      fidelityEv = diff % 4 === 0 || diff % 4 === 1 ? [1, 0] : [0, 1];
      effect = `wrote 10-bit (u,v) trit ribbon @ (${targetPos[0]},${targetPos[1]})`;
    }
  }

  // 5. Evaluate FDE judgment and grow/molt colony directly from the operation outcome
  const changed = outputMask !== tipNode.mask || changedCells > 0;
  const novel = !seenMasks.has(outputMask) || discovery !== null;
  seenMasks.add(outputMask);

  const changeEv: FDEPair = changed ? [1, 0] : [0, 1];
  const noveltyEv: FDEPair = novel ? [1, 0] : [0, 0];
  const judgment: FDEPair = [
    changeEv[0] && (noveltyEv[0] || fidelityEv[0]) ? 1 : 0,
    changeEv[1] || (noveltyEv[1] && fidelityEv[1]) ? 1 : 0,
  ];

  if (novel) stagnation = 0;
  else stagnation += 1;

  // Molt if stagnant or refuted
  if (stagnation >= 4 && !novel) {
    molts += 1;
    for (let dy = -3; dy <= 3; dy++) {
      for (let dx = -3; dx <= 3; dx++) {
        const mx = (tipNode.x + dx + W) % W;
        const my = (tipNode.y + dy + H) % H;
        if (!body[my * W + mx]) grid[my * W + mx] = 0;
      }
    }
    stagnation = 0;
  }

  // Grow a new compartment onto body at targetPos (keeping body bounded ~160 cells so sea remains visible)
  let newTipId = tipId;
  if (nodes.length < 180 && (judgment[0] === 1 || tick % 2 === 0)) {
    const newId = nodes.length;
    body[targetPos[1] * W + targetPos[0]] = 1;
    grid[targetPos[1] * W + targetPos[0]] = outputMask || 8;
    nodes.push({
      id: newId,
      parent: tipId,
      x: targetPos[0],
      y: targetPos[1],
      mask: outputMask,
      attention: judgment,
      bornTick: tick,
    });
    frontier.push(newId);
    if (frontier.length > 12) {
      frontier = frontier.slice(-12);
    }
    newTipId = newId;
  }

  // Advance 64-cell FDE clock
  const cIdx = (tick * 3) % 64;
  clockCells[cIdx] = judgment;
  clockCells[(cIdx + 1) % 64] = fidelityEv;

  const event: OperationEvent = {
    tick,
    kind: activeKind,
    tipId,
    tipPos: [tipNode.x, tipNode.y],
    targetPos,
    expression,
    inputA,
    inputB,
    outputMask,
    change: changeEv,
    novelty: noveltyEv,
    fidelity: fidelityEv,
    judgment,
    effect,
    mutated,
  };

  const nextRipples = prev.ripples
    .map((r) => ({ ...r, age: r.age + 1 }))
    .filter((r) => r.age < r.maxAge);
  if (discovery || mutated) {
    nextRipples.push({
      x: targetPos[0],
      y: targetPos[1],
      colorMask: outputMask || 8,
      age: 0,
      maxAge: discovery ? 8 : 5,
    });
  }

  const nextBeams = prev.beams
    .map((b) => ({ ...b, age: b.age + 1 }))
    .filter((b) => b.age < 6);
  nextBeams.push({
    x0: tipNode.x,
    y0: tipNode.y,
    x1: targetPos[0],
    y1: targetPos[1],
    mask: outputMask || 8,
    age: 0,
  });

  return {
    ...prev,
    tick,
    activeKind,
    grid,
    body,
    nodes,
    frontier,
    activeTipId: newTipId,
    seenMasks,
    seenSignatures,
    stagnation,
    molts,
    program,
    caRule,
    torus,
    horn,
    clockCells,
    recentEvents: [event, ...prev.recentEvents].slice(0, 28),
    discoveries: discovery ? [discovery, ...prev.discoveries].slice(0, 24) : prev.discoveries,
    ripples: nextRipples,
    beams: nextBeams,
    lastDeltaCells: changedCells,
  };
}

export function injectPerturbation(
  prev: ExplorerState,
  kind: 'b-shock' | 'neg-flip' | 'molt',
): ExplorerState {
  const { W, H } = prev;
  const grid = new Uint8Array(prev.grid);
  const body = new Uint8Array(prev.body);
  const tipNode = prev.nodes[prev.activeTipId] ?? prev.nodes[0];

  if (kind === 'b-shock') {
    for (let dy = -2; dy <= 2; dy++) {
      for (let dx = -2; dx <= 2; dx++) {
        const x = (tipNode.x + dx + W) % W;
        const y = (tipNode.y + dy + H) % H;
        grid[y * W + x] |= 8;
      }
    }
  } else if (kind === 'neg-flip') {
    for (let i = 0; i < grid.length; i++) {
      if (grid[i]) grid[i] = negFour(grid[i]);
    }
  } else {
    for (let dy = -5; dy <= 5; dy++) {
      for (let dx = -5; dx <= 5; dx++) {
        const x = (tipNode.x + dx + W) % W;
        const y = (tipNode.y + dy + H) % H;
        if (!body[y * W + x]) grid[y * W + x] = 0;
      }
    }
  }

  return {
    ...prev,
    grid,
    molts: kind === 'molt' ? prev.molts + 1 : prev.molts,
    ripples: [
      ...prev.ripples,
      { x: tipNode.x, y: tipNode.y, colorMask: kind === 'neg-flip' ? 6 : 8, age: 0, maxAge: 7 },
    ],
  };
}

export function explorerToReceipt(state: ExplorerState): OrganismReturn {
  const base = synthesizeOrganismRun(Math.max(4, Math.ceil(state.recentEvents.length / 6)), 8, true);
  const nodes: OrganismNode[] = state.nodes.map((n) => ({
    id: n.id,
    parent: n.parent,
    state: n.mask,
    boundary: 8,
    attention: n.attention,
  }));
  const actions = [...state.recentEvents].reverse().map((ev, idx) => ({
    id: idx,
    tip: ev.tipId,
    rule: idx % 6,
    change: ev.change,
    novelty: ev.novelty,
    fidelity: ev.fidelity,
    judgment: ev.judgment,
    generator_before: idx,
    generator_after: ev.mutated ? idx + 1 : idx,
    judge_before: 0,
    judge_after: fdeLabel(ev.judgment) === 'B' ? 1 : 0,
  }));

  return {
    ...base,
    source: nodes[0]?.state ?? 8,
    continuation: state.tick,
    frontier: state.frontier,
    nodes,
    clock: { cells: state.clockCells },
    actions: actions.length > 0 ? actions : base.actions,
    label: `explored-${state.tick}ticks-${state.discoveries.length}discoveries`,
  };
}

/**
 * Computes shortest periodic displacement (dx, dy) on an integer W x H torus.
 */
export function torusShortestDelta(
  x0: number,
  y0: number,
  x1: number,
  y1: number,
  W: number,
  H: number,
): [number, number] {
  let dx = x1 - x0;
  let dy = y1 - y0;
  if (dx > W / 2) dx -= W;
  else if (dx < -W / 2) dx += W;
  if (dy > H / 2) dy -= H;
  else if (dy < -H / 2) dy += H;
  return [dx, dy];
}

export function popcount4(mask: number): number {
  const m = mask & 15;
  return (m & 1) + ((m >> 1) & 1) + ((m >> 2) & 1) + ((m >> 3) & 1);
}

export function cloneExplorerState(state: ExplorerState): ExplorerState {
  return {
    ...state,
    grid: new Uint8Array(state.grid),
    body: new Uint8Array(state.body),
    nodes: state.nodes.map((n) => ({
      ...n,
      attention: [n.attention[0], n.attention[1]] as FDEPair,
    })),
    frontier: [...state.frontier],
    seenMasks: new Set(state.seenMasks),
    seenSignatures: new Set(state.seenSignatures),
    program: state.program.map((p) => ({ ...p })),
    caRule: {
      ...state.caRule,
      birthCounts: state.caRule.birthCounts.map((arr) => [...arr]) as [
        number[],
        number[],
        number[],
        number[],
      ],
      surviveCounts: state.caRule.surviveCounts.map((arr) => [...arr]) as [
        number[],
        number[],
        number[],
        number[],
      ],
    },
    torus: {
      ...state.torus,
      point: [...state.torus.point] as [number, number, number],
      amplitudes: state.torus.amplitudes.map((a) => [...a] as [number, number]),
    },
    horn: { ...state.horn },
    clockCells: state.clockCells.map((c) => [c[0], c[1]] as FDEPair),
    recentEvents: state.recentEvents.map((e) => ({
      ...e,
      tipPos: [...e.tipPos] as [number, number],
      targetPos: [...e.targetPos] as [number, number],
      change: [...e.change] as FDEPair,
      novelty: [...e.novelty] as FDEPair,
      fidelity: [...e.fidelity] as FDEPair,
      judgment: [...e.judgment] as FDEPair,
    })),
    discoveries: state.discoveries.map((d) => ({ ...d })),
    ripples: state.ripples.map((r) => ({ ...r })),
    beams: state.beams.map((b) => ({ ...b })),
  };
}

