import React, { useMemo, useState } from 'react';
import { GitBranch, Layers, RotateCw } from 'lucide-react';
import { OrganismReturn, treeLayout } from '../lib/organismReceipt';
import {
  FDEPair,
  TRANSFORMATION_OPS,
  fdeHex,
  fdeLabel,
  maskToSetString,
  maskToVgiString,
} from '../lib/sixteen3';

interface ColonyDetailViewProps {
  receipt: OrganismReturn;
}

const CYCLE_STEPS: {
  step: number;
  depth: number;
  mask: number;
  title: string;
  rail: FDEPair;
  desc: string;
}[] = [
  { step: 1, depth: 0, mask: 8, title: 'Enclosing B', rail: [1, 1], desc: 'Singleton B boundary opens an interior' },
  { step: 2, depth: 1, mask: 0, title: 'Opened empty interior', rail: [0, 0], desc: 'Empty subset mask 0 inside B' },
  { step: 3, depth: 1, mask: 1, title: 'Interior containing N', rail: [0, 0], desc: 'Singleton N (distinct from ∅)' },
  { step: 4, depth: 1, mask: 3, title: 'Articulation {N,T}', rail: [1, 0], desc: 'Truth support enters interior' },
  { step: 5, depth: 1, mask: 7, title: 'Articulation {N,T,F}', rail: [1, 1], desc: 'Falsity distinction co-held with T' },
  { step: 6, depth: 1, mask: 15, title: 'Complete interior {N,T,F,B}', rail: [1, 1], desc: 'Full powerset closes back into B' },
];

function heatCss(v: number): string {
  const t = Math.max(-1, Math.min(1, v));
  if (t >= 0) {
    const r = Math.floor(30 + 40 * t);
    const g = Math.floor(60 + 165 * t);
    const b = Math.floor(60 + 40 * t);
    return `rgb(${r},${g},${b})`;
  }
  const r = Math.floor(60 + 40 * -t);
  const g = Math.floor(60 + 30 * -t);
  const b = Math.floor(200 + 55 * -t);
  return `rgb(${r},${g},${b})`;
}

export const ColonyDetailView: React.FC<ColonyDetailViewProps> = ({ receipt }) => {
  const [selectedActionIdx, setSelectedActionIdx] = useState(
    Math.max(0, receipt.actions.length - 1),
  );
  const [cycleActive, setCycleActive] = useState(0);
  const [hoveredNodeId, setHoveredNodeId] = useState<number | null>(null);

  const clampedActionIdx = Math.min(selectedActionIdx, Math.max(0, receipt.actions.length - 1));
  const act = receipt.actions[clampedActionIdx];
  const revealedCount = act ? Math.min(receipt.nodes.length, clampedActionIdx + 2) : receipt.nodes.length;
  const visibleNodes = useMemo(
    () => receipt.nodes.filter((n) => n.id < revealedCount),
    [receipt.nodes, revealedCount],
  );

  const layoutWidth = 100;
  const { spans, depth, byId } = useMemo(
    () => treeLayout(visibleNodes, layoutWidth),
    [visibleNodes],
  );

  const maxDepth = useMemo(() => {
    let m = 0;
    depth.forEach((d) => {
      if (d > m) m = d;
    });
    return Math.max(1, m);
  }, [depth]);

  const frontierSet = useMemo(() => new Set(receipt.frontier), [receipt.frontier]);
  const hoveredNode = hoveredNodeId !== null ? byId.get(hoveredNodeId) : undefined;

  return (
    <div className="space-y-4">
      {/* Constitutive B-to-B Cycle (matching organism/README.md + v4-organism.png) */}
      <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
        <div className="mb-4 flex flex-wrap items-center justify-between gap-3">
          <div>
            <h2 className="text-base font-semibold text-slate-100">
              Dialetheic Organism Constitutive Cycle
            </h2>
            <p className="mt-0.5 font-mono text-xs text-slate-400">
              8 ([B]) → 0 → 1 → 3 → 7 → 15 → 8 · [support, refutation] evidence rails
            </p>
          </div>
          <button
            onClick={() => setCycleActive((c) => (c + 1) % CYCLE_STEPS.length)}
            className="inline-flex items-center gap-1.5 rounded-lg border border-amber-500/40 bg-amber-500/15 px-3 py-1.5 text-xs font-medium text-amber-200 transition hover:bg-amber-500/25"
          >
            <RotateCw className="h-3.5 w-3.5" />
            Step Cycle ({cycleActive + 1}/6)
          </button>
        </div>

        <div className="grid grid-cols-1 gap-4 lg:grid-cols-12">
          {/* Circular Cycle SVG */}
          <div className="flex items-center justify-center rounded-xl border border-slate-800/80 bg-[#07090e] p-4 lg:col-span-5">
            <svg viewBox="0 0 320 300" className="h-64 w-full max-w-[320px]">
              <defs>
                <marker
                  id="arrowGold"
                  markerWidth="6"
                  markerHeight="6"
                  refX="5"
                  refY="3"
                  orient="auto"
                >
                  <path d="M0,0 L6,3 L0,6 Z" fill="#f59e0b" />
                </marker>
              </defs>

              <text x="160" y="144" textAnchor="middle" className="fill-slate-400 font-mono text-[10px]">
                CONSTITUTIVE
              </text>
              <text x="160" y="160" textAnchor="middle" className="fill-amber-400 font-mono text-[11px] font-semibold">
                B-TO-B CYCLE
              </text>

              {CYCLE_STEPS.map((_cs, idx) => {
                const angle = -Math.PI / 2 + (idx * 2 * Math.PI) / 6;
                const nextAngle = -Math.PI / 2 + (((idx + 1) % 6) * 2 * Math.PI) / 6;
                const r = 104;
                const x1 = 160 + r * Math.cos(angle + 0.34);
                const y1 = 150 + r * Math.sin(angle + 0.34);
                const x2 = 160 + r * Math.cos(nextAngle - 0.34);
                const y2 = 150 + r * Math.sin(nextAngle - 0.34);
                return (
                  <path
                    key={`arc-${idx}`}
                    d={`M ${x1} ${y1} A ${r} ${r} 0 0 1 ${x2} ${y2}`}
                    fill="none"
                    stroke={idx === cycleActive ? '#f59e0b' : '#b45309'}
                    strokeWidth={idx === cycleActive ? 2.2 : 1.3}
                    strokeOpacity={idx === cycleActive ? 1 : 0.65}
                    markerEnd="url(#arrowGold)"
                  />
                );
              })}

              {CYCLE_STEPS.map((cs, idx) => {
                const angle = -Math.PI / 2 + (idx * 2 * Math.PI) / 6;
                const r = 104;
                const cx = 160 + r * Math.cos(angle);
                const cy = 150 + r * Math.sin(angle);
                const active = idx === cycleActive;
                const stroke = fdeHex(cs.rail);
                const shortSet =
                  cs.mask === 0 ? '∅' : maskToSetString(cs.mask).replace(/[{}]/g, '');
                return (
                  <g
                    key={cs.step}
                    onClick={() => setCycleActive(idx)}
                    className="cursor-pointer"
                  >
                    <circle
                      cx={cx}
                      cy={cy}
                      r={active ? 29 : 25}
                      fill={active ? '#161b26' : '#0b0e14'}
                      stroke={stroke}
                      strokeWidth={active ? 2.6 : 1.6}
                    />
                    <text
                      x={cx}
                      y={cy - 2}
                      textAnchor="middle"
                      className="fill-slate-100 font-mono text-[11px] font-semibold"
                    >
                      {cs.mask}:{shortSet}
                    </text>
                    <text
                      x={cx}
                      y={cy + 12}
                      textAnchor="middle"
                      className="fill-slate-400 font-mono text-[9px]"
                    >
                      [{cs.rail[0]},{cs.rail[1]}]
                    </text>
                  </g>
                );
              })}
            </svg>
          </div>

          {/* 6 Articulation Cards */}
          <div className="grid grid-cols-1 gap-2.5 sm:grid-cols-2 lg:col-span-7">
            {CYCLE_STEPS.map((cs, idx) => {
              const active = idx === cycleActive;
              const hex = fdeHex(cs.rail);
              return (
                <button
                  key={cs.step}
                  onClick={() => setCycleActive(idx)}
                  className={`rounded-xl border p-3 text-left transition ${
                    active
                      ? 'border-amber-500/60 bg-amber-500/10'
                      : 'border-slate-800/80 bg-[#07090e] hover:border-slate-700'
                  }`}
                >
                  <div className="flex items-center justify-between font-mono text-[11px]">
                    <span className="text-slate-400">
                      step {cs.step} · d={cs.depth}
                    </span>
                    <span className="rounded border border-slate-700 bg-slate-900 px-1.5 py-0.5 text-slate-200">
                      {cs.mask} {maskToSetString(cs.mask)}
                    </span>
                  </div>
                  <div className="mt-1.5 text-xs font-medium text-slate-100">{cs.title}</div>
                  <div className="mt-0.5 text-[11px] text-slate-400">{cs.desc}</div>
                  <div className="mt-2 flex items-center justify-between border-t border-slate-800/70 pt-1.5 font-mono text-[11px]">
                    <span className="text-slate-500">
                      rail [{cs.rail[0]},{cs.rail[1]}] · vgi {maskToVgiString(cs.mask)}
                    </span>
                    <span style={{ color: hex }} className="font-semibold">
                      {fdeLabel(cs.rail)}
                    </span>
                  </div>
                </button>
              );
            })}
          </div>
        </div>
      </div>

      {/* Colony Icicle Tree + Instrument Panel (--detail) */}
      <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
        <div className="mb-3 flex flex-wrap items-center justify-between gap-3">
          <div className="flex items-center gap-2">
            <GitBranch className="h-4 w-4 text-emerald-400" />
            <div>
              <h3 className="text-sm font-semibold text-slate-100">
                Colony Icicle &amp; Instrument Panel <span className="font-mono text-xs text-slate-400">pixels replay --detail</span>
              </h3>
            </div>
          </div>

          <div className="flex items-center gap-3 font-mono text-xs">
            <span className="text-slate-400">
              Action {clampedActionIdx + 1}/{Math.max(1, receipt.actions.length)}
            </span>
            <input
              type="range"
              min={0}
              max={Math.max(0, receipt.actions.length - 1)}
              value={clampedActionIdx}
              onChange={(e) => setSelectedActionIdx(Number(e.target.value))}
              className="w-36 accent-emerald-400"
            />
          </div>
        </div>

        <div className="grid grid-cols-1 gap-4 lg:grid-cols-12">
          {/* Icicle Tree */}
          <div className="rounded-xl border border-slate-800/80 bg-[#07090e] p-3 lg:col-span-6">
            <div className="mb-2 flex items-center justify-between text-xs">
              <span className="font-medium text-slate-200">
                Compartment Lineage Icicle ({visibleNodes.length} nodes)
              </span>
              <span className="font-mono text-[11px] text-slate-400">
                {hoveredNode
                  ? `node #${hoveredNode.id} (parent ${hoveredNode.parent}) · state ${hoveredNode.state} ${maskToSetString(hoveredNode.state)}`
                  : 'hover a compartment span'}
              </span>
            </div>
            <div className="space-y-1 overflow-x-auto">
              {Array.from({ length: maxDepth + 1 }, (_, d) => {
                const rowNodes = visibleNodes.filter((n) => (depth.get(n.id) ?? 0) === d);
                if (rowNodes.length === 0) return null;
                return (
                  <div key={d} className="relative h-5 w-full rounded bg-slate-950/80">
                    {rowNodes.map((n) => {
                      const [x0, x1] = spans.get(n.id) ?? [0, 0];
                      const wPct = Math.max(0.8, ((x1 - x0) / layoutWidth) * 100);
                      const leftPct = (x0 / layoutWidth) * 100;
                      const isTip = act?.tip === n.id;
                      const isFrontier = frontierSet.has(n.id);
                      const bg = isTip ? '#ffffff' : fdeHex(n.attention);
                      return (
                        <div
                          key={n.id}
                          onMouseEnter={() => setHoveredNodeId(n.id)}
                          onMouseLeave={() => setHoveredNodeId(null)}
                          style={{
                            left: `${leftPct}%`,
                            width: `${wPct}%`,
                            backgroundColor: bg,
                            opacity: isTip ? 1 : isFrontier ? 0.9 : 0.42,
                          }}
                          className="absolute top-0.5 bottom-0.5 cursor-pointer rounded-[2px] border border-[#07090e] transition-opacity hover:opacity-100"
                          title={`node ${n.id} · parent ${n.parent} · state ${maskToSetString(n.state)} · att ${fdeLabel(n.attention)}`}
                        />
                      );
                    })}
                  </div>
                );
              })}
            </div>

            {/* VGI Parameter Heatmap */}
            <div className="mt-4 border-t border-slate-800/80 pt-3">
              <div className="mb-1.5 flex items-center justify-between text-xs">
                <span className="font-medium text-slate-200">VGI Learner Parameter Heatmap</span>
                <span className="font-mono text-[11px] text-slate-400">
                  {receipt.learner.parameters.length} buckets · clock {receipt.learner.optimizer_clock}
                </span>
              </div>
              {receipt.learner.parameters.length > 0 ? (
                <div className="grid grid-cols-32 gap-[1px] rounded bg-[#0a0d14] p-1">
                  {receipt.learner.parameters.slice(0, 256).map((v, idx) => (
                    <div
                      key={idx}
                      className="h-2.5 rounded-[1px]"
                      style={{ backgroundColor: heatCss(v) }}
                      title={`param[${idx}] = ${v.toFixed(4)}`}
                    />
                  ))}
                </div>
              ) : (
                <div className="rounded border border-slate-800 bg-[#0d111a] p-2 text-xs text-slate-500">
                  Exact native control run (no VGI parameter array attached).
                </div>
              )}
            </div>
          </div>

          {/* 6 Transformation Programs & 16-State Prediction Raster */}
          <div className="rounded-xl border border-slate-800/80 bg-[#07090e] p-3 lg:col-span-6">
            <div className="mb-2 flex items-center justify-between text-xs">
              <div className="flex items-center gap-1.5 font-medium text-slate-200">
                <Layers className="h-3.5 w-3.5 text-cyan-400" />
                Transformation Rules &amp; 16-State Prediction Rasters
              </div>
              <span className="font-mono text-[10px] text-slate-500">exp · fid · s=0..15</span>
            </div>

            <div className="space-y-2">
              {receipt.rules.slice(0, 6).map((rule, rIdx) => {
                const opMeta = TRANSFORMATION_OPS[rIdx];
                const isActiveRule = act?.rule === rIdx;
                const pred =
                  isActiveRule && act?.prediction_after ? act.prediction_after : rule.prediction;
                return (
                  <div
                    key={rIdx}
                    className={`rounded-lg border p-2 ${
                      isActiveRule
                        ? 'border-amber-500/50 bg-amber-500/10'
                        : 'border-slate-800/80 bg-[#0d111a]'
                    }`}
                  >
                    <div className="flex items-center justify-between gap-2">
                      <div className="flex items-center gap-2 font-mono text-xs">
                        <span className="w-16 font-semibold text-slate-200">
                          {opMeta?.name ?? `rule_${rIdx}`}
                        </span>
                        <span
                          className="rounded px-1.5 py-0.5 text-[10px]"
                          style={{
                            backgroundColor: `${fdeHex(rule.experience)}22`,
                            color: fdeHex(rule.experience),
                          }}
                        >
                          exp {fdeLabel(rule.experience)}
                        </span>
                        <span
                          className="rounded px-1.5 py-0.5 text-[10px]"
                          style={{
                            backgroundColor: `${fdeHex(rule.fidelity)}22`,
                            color: fdeHex(rule.fidelity),
                          }}
                        >
                          fid {fdeLabel(rule.fidelity)}
                        </span>
                      </div>
                      <div className="grid grid-cols-16 gap-0.5">
                        {Array.from({ length: 16 }, (_, s) => {
                          const entry = pred?.[s] ?? [];
                          const active = entry.length > 0;
                          return (
                            <div
                              key={s}
                              title={`state ${s} ${maskToSetString(s)} -> ${active ? entry.join(',') : '∅'}`}
                              className={`h-3.5 w-2.5 rounded-[2px] ${
                                active ? 'bg-blue-500' : 'bg-slate-800'
                              }`}
                            />
                          );
                        })}
                      </div>
                    </div>
                  </div>
                );
              })}
            </div>
          </div>
        </div>
      </div>
    </div>
  );
};
