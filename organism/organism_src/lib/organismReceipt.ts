import {
  FDEPair,
  TRANSFORMATION_OPS,
  joinI,
  leF,
  leI,
  leT,
  negFour,
} from './sixteen3';

export interface OrganismNode {
  id: number;
  parent: number;
  state: number;
  boundary: number;
  attention: FDEPair;
  articulation?: number[];
}

export interface OrganismRule {
  id?: number;
  instructions?: [number, number][];
  experience: FDEPair;
  fidelity: FDEPair;
  prediction: number[][];
}

export interface LifeTaskSnapshot {
  schema: 'sixteen3-life-v1';
  width: number;
  height: number;
  boundary: 'dead' | 'toroidal';
  generation: number;
  generation_limit?: number;
  cells: number[];
  births?: [number, number, number, number];
  deaths?: [number, number, number, number];
}

export interface FactorOperation {
  before_factor?: string;
  factor?: string;
  eliminated?: boolean | string;
  learning_context?: {
    fields: { name: string; word: { numeral?: string; cells: string[] } }[];
  };
  toroidal_operation?: Record<string, unknown>;
}

export interface OrganismAction {
  id?: number;
  tip: number;
  rule: number;
  change: FDEPair;
  novelty: FDEPair;
  fidelity: FDEPair;
  judgment: FDEPair;
  generator_before: unknown;
  generator_after: unknown;
  judge_before: unknown;
  judge_after: unknown;
  prediction_after?: number[][];
  cost_after?: { cells: FDEPair[] };
  task_operations?: { state?: LifeTaskSnapshot | string; retained_state?: LifeTaskSnapshot | string }[];
}

export interface OrganismTask {
  schema?: string;
  source_word?: string;
  factor_cursor?: string;
  operations?: FactorOperation[];
  result?: {
    exact_product?: boolean;
    p?: string;
    q?: string;
    remainder?: string;
  };
  // sixteen3-life-v1 fields
  width?: number;
  height?: number;
  boundary?: 'dead' | 'toroidal';
  generation?: number;
  generation_limit?: number;
  cells?: number[];
  births?: [number, number, number, number];
  deaths?: [number, number, number, number];
}

export interface OrganismReturn {
  source: number;
  continuation: number;
  frontier: number[];
  nodes: OrganismNode[];
  rules: OrganismRule[];
  judge_program?: number[];
  generator_program?: number[];
  clock: { cells: FDEPair[] };
  learner: {
    optimizer_clock: number;
    parameters: number[];
  };
  actions: OrganismAction[];
  task?: OrganismTask;
  isSynthetic?: boolean;
  label?: string;
}

// Direct port of pixels.py colony_positions()
export function colonyPositions(
  nodes: OrganismNode[],
  w: number,
  h: number,
): Map<number, [number, number]> {
  const pos = new Map<number, [number, number]>();
  if (nodes.length === 0 || w <= 0 || h <= 0) return pos;
  const sorted = [...nodes].sort((a, b) => a.id - b.id);
  const root = sorted[0].id;
  const rootPt: [number, number] = [Math.floor(w / 2), Math.floor(h / 2)];
  pos.set(root, rootPt);
  const occupied = new Set<string>([`${rootPt[0]},${rootPt[1]}`]);

  const maxR = Math.max(w, h);
  const offsets: [number, number, number, number][] = [];
  for (let dx = -maxR; dx <= maxR; dx++) {
    for (let dy = -maxR; dy <= maxR; dy++) {
      offsets.push([dx, dy, dx * dx + dy * dy, Math.atan2(dy, dx)]);
    }
  }
  offsets.sort((a, b) => (a[2] !== b[2] ? a[2] - b[2] : a[3] - b[3]));

  for (const n of sorted) {
    if (n.id === root) continue;
    const parentPos = pos.get(n.parent) ?? rootPt;
    for (const [dx, dy] of offsets) {
      const cx = parentPos[0] + dx;
      const cy = parentPos[1] + dy;
      if (cx >= 0 && cx < w && cy >= 0 && cy < h) {
        const key = `${cx},${cy}`;
        if (!occupied.has(key)) {
          pos.set(n.id, [cx, cy]);
          occupied.add(key);
          break;
        }
      }
    }
  }
  return pos;
}

// Direct port of pixels.py tree_layout()
export function treeLayout(
  nodes: OrganismNode[],
  width: number,
): {
  spans: Map<number, [number, number]>;
  depth: Map<number, number>;
  byId: Map<number, OrganismNode>;
} {
  const children = new Map<number, number[]>();
  const byId = new Map<number, OrganismNode>();
  for (const n of nodes) {
    byId.set(n.id, n);
    if (n.id !== n.parent) {
      const arr = children.get(n.parent) ?? [];
      arr.push(n.id);
      children.set(n.parent, arr);
    }
  }
  const leaves = new Map<number, number>();
  const sortedIds = [...byId.keys()].sort((a, b) => a - b);
  const root = sortedIds[0] ?? 0;

  const count = (id: number): number => {
    const cs = children.get(id) ?? [];
    if (cs.length === 0) {
      leaves.set(id, 1);
      return 1;
    }
    let sum = 0;
    for (const c of cs) sum += count(c);
    leaves.set(id, sum);
    return sum;
  };
  count(root);

  const spans = new Map<number, [number, number]>();
  const assign = (id: number, x0: number, x1: number) => {
    spans.set(id, [x0, x1]);
    let cx = x0;
    const tot = Math.max(1, leaves.get(id) ?? 1);
    for (const c of children.get(id) ?? []) {
      const w = Math.floor(((x1 - x0) * (leaves.get(c) ?? 1)) / tot);
      assign(c, cx, cx + w);
      cx += w;
    }
  };
  assign(root, 0, width);

  const depth = new Map<number, number>();
  depth.set(root, 0);
  for (const i of sortedIds) {
    for (const c of children.get(i) ?? []) {
      depth.set(c, (depth.get(i) ?? 0) + 1);
    }
  }

  return { spans, depth, byId };
}

function fdeAnd(a: FDEPair, b: FDEPair): FDEPair {
  return [a[0] && b[0] ? 1 : 0, a[1] || b[1] ? 1 : 0];
}

function fdeOr(a: FDEPair, b: FDEPair): FDEPair {
  return [a[0] || b[0] ? 1 : 0, a[1] && b[1] ? 1 : 0];
}

function fdeNeg(a: FDEPair): FDEPair {
  return [a[1], a[0]];
}

function advanceFdeClock(cells: FDEPair[], stepIdx: number): FDEPair[] {
  const next = cells.map((c): FDEPair => [c[0], c[1]]);
  // FDE carry ripple across 64 cells preserving N/B
  let carry: FDEPair = [1, 0]; // T pulse
  const offset = (stepIdx * 3) % 64;
  for (let k = 0; k < 64; k++) {
    const idx = (offset + k) % 64;
    const cur = next[idx];
    const sum = fdeOr(fdeAnd(cur, fdeNeg(carry)), fdeAnd(fdeNeg(cur), carry));
    const nextCarry = fdeAnd(cur, carry);
    next[idx] = sum;
    carry = nextCarry;
    if (carry[0] === 0 && carry[1] === 0 && k > 4) break;
  }
  return next;
}

/**
 * Generates an authentic deterministic organism growth receipt following
 * organism/README.md & PIXELS.md:
 * - Root node 0 with enclosing boundary B (or sourceMask)
 * - 6 initial transformation rules (join_i, meet_i, join_t, meet_t, join_f, meet_f)
 * - Every newborn node i+1 has parent == act.tip
 * - Frontier tip rotation (12 active tips taking turns in longer runs)
 * - Generator revisions trigger molts; Judge revisions trigger ripples
 * - 64-cell FDE instruction clock & VGI continuous parameter memory
 */
export function synthesizeOrganismRun(steps = 12, sourceMask = 8, vgi = true): OrganismReturn {
  const actionsPerStep = 6;
  const totalActions = Math.max(1, steps * actionsPerStep);

  const nodes: OrganismNode[] = [
    {
      id: 0,
      parent: 0,
      state: sourceMask,
      boundary: sourceMask || 8,
      attention: [1, 1], // B
      articulation: [0, 1, 3, 7, 15],
    },
  ];

  const rules: OrganismRule[] = [0, 1, 2, 3, 4, 5].map((rIdx) => {
    const op = TRANSFORMATION_OPS[rIdx];
    const prediction: number[][] = [];
    for (let s = 0; s < 16; s++) {
      const out = op.fn(s, sourceMask);
      prediction.push(out !== 0 ? [out] : []);
    }
    return {
      id: rIdx,
      instructions: [[rIdx, sourceMask]],
      experience: [0, 0],
      fidelity: [1, 0],
      prediction,
    };
  });

  let clockCells: FDEPair[] = Array.from({ length: 64 }, (_, i): FDEPair => {
    if (i === 0) return [1, 1];
    if (i % 8 === 0) return [1, 0];
    return [0, 0];
  });

  // 256 downsampled VGI parameters (visualized in --detail heatmap)
  const params = Array.from({ length: 256 }, (_, i) =>
    Math.tanh(Math.sin(i * 0.37 + sourceMask * 0.5) * 0.85),
  );

  let frontier: number[] = [0];
  const seenStates = new Set<number>([sourceMask]);
  const actions: OrganismAction[] = [];
  let genVersion = 0;
  let judgeVersion = 0;

  for (let i = 0; i < totalActions; i++) {
    const ruleIdx = i % 6;
    const rule = rules[ruleIdx];

    // Select tip from frontier prioritizing T-supported, then B, then N, then F
    let tip = frontier[0];
    const scored = frontier.map((fid, idx) => {
      const att = nodes[fid].attention;
      const rank =
        att[0] === 1 && att[1] === 0 ? 4 :
        att[0] === 1 && att[1] === 1 ? 3 :
        att[0] === 0 && att[1] === 0 ? 2 : 1;
      // Rotate tips cyclically so up to 12 pseudopods take turns
      return { fid, score: rank * 100 - ((idx + i) % Math.max(1, frontier.length)) };
    });
    scored.sort((a, b) => b.score - a.score);
    tip = scored[0].fid;

    const tipNode = nodes[tip];
    const op = TRANSFORMATION_OPS[ruleIdx];
    const operand = (sourceMask ^ ((i >> 1) & 15)) || 8;
    const nativeOut = op.fn(tipNode.state, operand);

    // VGI learned proposal occasionally disagrees (yielding B evidence)
    const vgiProposal = vgi && (i % 7 === 3 || i % 11 === 5)
      ? joinI(nativeOut, negFour(tipNode.state))
      : nativeOut;
    const finalOut = vgi ? vgiProposal : nativeOut;

    const changed = finalOut !== tipNode.state;
    const novel = !seenStates.has(finalOut);
    seenStates.add(finalOut);

    const fidelityOk = finalOut === nativeOut;
    const dirConsistent =
      (leI(tipNode.state, finalOut) ? 1 : 0) +
      (leT(tipNode.state, finalOut) ? 1 : 0) +
      (leF(tipNode.state, finalOut) ? 1 : 0);

    const changeEv: FDEPair = changed ? [1, 0] : [0, 1];
    const noveltyEv: FDEPair = novel ? [1, 0] : [0, 0];
    const fidelityEv: FDEPair =
      fidelityOk && dirConsistent >= 1 ? [1, 0] :
      !fidelityOk && changed ? [1, 1] : [0, 1];

    const judgment: FDEPair = fdeAnd(changeEv, fdeOr(noveltyEv, fidelityEv));

    const genBefore = genVersion;
    const judgeBefore = judgeVersion;

    // Program revisions: generator molts on stationary/refuted cycles, judge ripples periodically
    if (!changed && i > 3 && i % 9 === 0) {
      genVersion += 1;
    } else if (vgi && fidelityEv[0] === 1 && fidelityEv[1] === 1 && i % 5 === 0) {
      judgeVersion += 1;
    }

    clockCells = advanceFdeClock(clockCells, i);

    // Update rule experience & predictions
    rule.experience = fdeOr(rule.experience, judgment);
    rule.fidelity = fidelityEv;
    const predAfter = rule.prediction.map((row, s) => {
      if (s === tipNode.state) {
        return finalOut !== 0 ? [finalOut] : [];
      }
      return row;
    });
    rule.prediction = predAfter;

    // Update VGI parameter slice
    if (vgi) {
      for (let p = 0; p < 16; p++) {
        const idx = (i * 17 + p * 13) % params.length;
        const delta = (judgment[0] ? 0.14 : -0.11) + (judgment[1] ? -0.06 : 0.04);
        params[idx] = Math.max(-1, Math.min(1, params[idx] * 0.92 + delta));
      }
    }

    // Create child compartment: parent == acting tip
    const newId = nodes.length;
    const childArt = [0, 1, 3, 7, 15];
    nodes.push({
      id: newId,
      parent: tip,
      state: finalOut || (sourceMask || 8),
      boundary: 8,
      attention: judgment,
      articulation: childArt,
    });

    // Keep frontier capped around 12 active tips
    frontier.push(newId);
    if (frontier.length > 12) {
      // retire an older non-T node
      const retireIdx = frontier.findIndex((id) => nodes[id].attention[0] === 0);
      frontier.splice(retireIdx >= 0 ? retireIdx : 0, 1);
    }

    actions.push({
      id: i,
      tip,
      rule: ruleIdx,
      change: changeEv,
      novelty: noveltyEv,
      fidelity: fidelityEv,
      judgment,
      generator_before: genBefore,
      generator_after: genVersion,
      judge_before: judgeBefore,
      judge_after: judgeVersion,
      prediction_after: predAfter.map((r) => [...r]),
      cost_after: { cells: clockCells.map((c): FDEPair => [c[0], c[1]]) },
    });
  }

  return {
    source: sourceMask,
    continuation: steps,
    frontier,
    nodes,
    rules,
    judge_program: [0, 1, 4, 2, 5],
    generator_program: [6, 0, genVersion],
    clock: { cells: clockCells },
    learner: {
      optimizer_clock: vgi ? totalActions * 54 : 0,
      parameters: params,
    },
    actions,
    isSynthetic: true,
    label: `synthetic-${steps}step-mask${sourceMask}${vgi ? '-vgi' : '-exact'}`,
  };
}

export function parseOrganismReturn(jsonText: string, label = 'uploaded-return.json'): OrganismReturn {
  const raw = JSON.parse(jsonText);
  if (!raw || !Array.isArray(raw.nodes) || !Array.isArray(raw.actions)) {
    throw new Error('Invalid return.json: expected "nodes" and "actions" arrays.');
  }
  return {
    source: typeof raw.source === 'number' ? raw.source : 8,
    continuation: typeof raw.continuation === 'number' ? raw.continuation : raw.actions.length,
    frontier: Array.isArray(raw.frontier) ? raw.frontier : [],
    nodes: raw.nodes,
    rules: Array.isArray(raw.rules) ? raw.rules : [],
    judge_program: raw.judge_program,
    generator_program: raw.generator_program,
    clock: raw.clock?.cells ? raw.clock : { cells: Array.from({ length: 64 }, (): FDEPair => [0, 0]) },
    learner: {
      optimizer_clock: raw.learner?.optimizer_clock ?? 0,
      parameters: Array.isArray(raw.learner?.parameters) ? raw.learner.parameters : [],
    },
    actions: raw.actions,
    task: raw.task,
    isSynthetic: false,
    label,
  };
}
