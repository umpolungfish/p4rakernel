import React, { useCallback, useEffect, useMemo, useRef, useState } from 'react';
import {
  Activity,
  Camera,
  Download,
  Pause,
  Play,
  RotateCcw,
  SkipForward,
  Sparkles,
  Trash2,
  Zap,
} from 'lucide-react';
import { OrganismReturn, colonyPositions, synthesizeOrganismRun } from '../lib/organismReceipt';
import { populations, stepHybrid } from '../lib/lifeEngine';
import {
  ATOMS,
  TRANSFORMATION_OPS,
  fdeHex,
  fdeLabel,
  maskToSetString,
} from '../lib/sixteen3';
import {
  Beam3D,
  Node3D,
  Organism3DCanvas,
  Organism3DHandle,
  Ripple3D,
  Topology3DMode,
} from './Organism3DCanvas';

interface AmoebaViewProps {
  receipt: OrganismReturn;
  onGenerateRun: (next: OrganismReturn) => void;
}

const GRID_W = 96;
const GRID_H = 54;

type PaintTool = 'glider' | 'B' | 'T' | 'F' | 'N' | 'erase';

interface SimState {
  grid: Uint8Array;
  body: Uint8Array;
  actionIdx: number;
  subTick: number;
  revealed: number;
  gen: number;
  molts: number;
  ripplesCount: number;
  ripples: Ripple3D[];
  beams: Beam3D[];
  idle: boolean;
}

export const AmoebaView: React.FC<AmoebaViewProps> = ({ receipt, onGenerateRun }) => {
  const threeRef = useRef<Organism3DHandle | null>(null);

  const [playing, setPlaying] = useState(true);
  const [fps, setFps] = useState(8);
  const [perAction, setPerAction] = useState(2);
  const [seaGliders, setSeaGliders] = useState(8);
  const [paintTool, setPaintTool] = useState<PaintTool>('glider');
  const [topology, setTopology] = useState<Topology3DMode>('torus');
  const [capturedSnaps, setCapturedSnaps] = useState<{ id: string; gen: number; url: string }[]>([]);

  // Synth controls when user wants to grow a new run
  const [growSteps, setGrowSteps] = useState(12);
  const [sourceMask, setSourceMask] = useState(receipt.source ?? 8);
  const [vgiAttached, setVgiAttached] = useState(true);

  const positions = useMemo(
    () => colonyPositions(receipt.nodes, GRID_W, GRID_H),
    [receipt.nodes],
  );

  const nodeById = useMemo(() => {
    const map = new Map<number, (typeof receipt.nodes)[number]>();
    for (const n of receipt.nodes) map.set(n.id, n);
    return map;
  }, [receipt.nodes]);

  const initSimulation = useCallback(
    (gliderCount: number): SimState => {
      const grid = new Uint8Array(GRID_W * GRID_H);
      const body = new Uint8Array(GRID_W * GRID_H);

      // Seed Conway gliders in T layer (bit 2), matching cmd_evolve in pixels.py
      for (let g = 0; g < gliderCount; g++) {
        const ox = 4 + Math.floor(Math.random() * (GRID_W - 10));
        const oy = 4 + Math.floor(Math.random() * (GRID_H - 10));
        const glider: [number, number][] = [[0, 1], [1, 2], [2, 0], [2, 1], [2, 2]];
        for (const [dy, dx] of glider) {
          grid[(oy + dy) * GRID_W + (ox + dx)] |= 2;
        }
      }

      // Seed root node 0
      const p0 = positions.get(0);
      const n0 = nodeById.get(0);
      if (p0 && n0) {
        grid[p0[1] * GRID_W + p0[0]] |= n0.state || n0.boundary || 8;
        body[p0[1] * GRID_W + p0[0]] = 1;
      }

      return {
        grid,
        body,
        actionIdx: 0,
        subTick: 0,
        revealed: 1,
        gen: 0,
        molts: 0,
        ripplesCount: 0,
        ripples: p0 ? [{ x: p0[0], y: p0[1], colorMask: 8, age: 0, maxAge: 5 }] : [],
        beams: [],
        idle: receipt.actions.length === 0,
      };
    },
    [nodeById, positions, receipt.actions.length],
  );

  const simRef = useRef<SimState>(initSimulation(seaGliders));
  const [hud, setHud] = useState({
    actionIdx: 0,
    gen: 0,
    molts: 0,
    ripplesCount: 0,
    revealed: 1,
    idle: false,
    pops: [0, 0, 0, 0] as [number, number, number, number],
    version: 0,
  });

  const resetSim = useCallback(
    (gliders = seaGliders) => {
      const s = initSimulation(gliders);
      simRef.current = s;
      setHud((prev) => ({
        actionIdx: 0,
        gen: 0,
        molts: 0,
        ripplesCount: 0,
        revealed: s.revealed,
        idle: s.idle,
        pops: populations(s.grid),
        version: prev.version + 1,
      }));
    },
    [initSimulation, seaGliders],
  );

  useEffect(() => {
    resetSim(seaGliders);
  }, [receipt, resetSim, seaGliders]);

  const advanceOneTick = useCallback(() => {
    const s = simRef.current;
    const actions = receipt.actions;

    s.beams = s.beams
      .map((b) => ({ ...b, age: b.age + 1 }))
      .filter((b) => b.age < 6);
    s.ripples = s.ripples
      .map((r) => ({ ...r, age: r.age + 1 }))
      .filter((r) => r.age < r.maxAge);

    if (!s.idle && s.actionIdx < actions.length) {
      const act = actions[s.actionIdx];
      const tipPos = positions.get(act.tip) ?? [Math.floor(GRID_W / 2), Math.floor(GRID_H / 2)];

      if (s.subTick === 0) {
        const targetRevealed = Math.min(s.actionIdx + 2, receipt.nodes.length);
        while (s.revealed < targetRevealed) {
          const nid = s.revealed;
          s.revealed += 1;
          const pt = positions.get(nid);
          const node = nodeById.get(nid);
          if (pt && node) {
            const mask = node.state || node.boundary || 8;
            s.grid[pt[1] * GRID_W + pt[0]] |= mask;
            s.body[pt[1] * GRID_W + pt[0]] = 1;
            const parentPt = positions.get(node.parent) ?? tipPos;
            s.beams.push({
              x0: parentPt[0],
              y0: parentPt[1],
              x1: pt[0],
              y1: pt[1],
              mask,
              age: 0,
            });
            s.ripples.push({ x: pt[0], y: pt[1], colorMask: mask, age: 0, maxAge: 5 });
          }
        }

        // Generator revision -> molt 9x9 neighborhood around acting tip
        if (JSON.stringify(act.generator_before) !== JSON.stringify(act.generator_after)) {
          s.molts += 1;
          for (let dy = -4; dy <= 4; dy++) {
            for (let dx = -4; dx <= 4; dx++) {
              const gx = (tipPos[0] + dx + GRID_W) % GRID_W;
              const gy = (tipPos[1] + dy + GRID_H) % GRID_H;
              if (!s.body[gy * GRID_W + gx]) {
                s.grid[gy * GRID_W + gx] = 0;
              }
            }
          }
          s.ripples.push({ x: tipPos[0], y: tipPos[1], colorMask: 8, age: 0, maxAge: 7 });
          s.ripplesCount += 1;
        } else if (JSON.stringify(act.judge_before) !== JSON.stringify(act.judge_after)) {
          s.ripples.push({ x: tipPos[0], y: tipPos[1], colorMask: 6, age: 0, maxAge: 6 });
          s.ripplesCount += 1;
        }
      }

      s.grid = stepHybrid(s.grid, GRID_W, GRID_H, s.body);
      s.gen += 1;

      s.subTick += 1;
      if (s.subTick >= perAction) {
        s.subTick = 0;
        if (s.actionIdx + 1 < actions.length) {
          s.actionIdx += 1;
        } else {
          s.idle = true;
        }
      }
    } else {
      s.idle = true;
      s.grid = stepHybrid(s.grid, GRID_W, GRID_H, s.body);
      s.gen += 1;
    }

    setHud((prev) => ({
      actionIdx: s.actionIdx,
      gen: s.gen,
      molts: s.molts,
      ripplesCount: s.ripplesCount,
      revealed: s.revealed,
      idle: s.idle,
      pops: populations(s.grid),
      version: prev.version + 1,
    }));
  }, [nodeById, perAction, positions, receipt.actions, receipt.nodes.length]);

  useEffect(() => {
    if (!playing) return;
    const ms = Math.max(30, Math.round(1000 / fps));
    const timer = window.setInterval(() => {
      advanceOneTick();
    }, ms);
    return () => window.clearInterval(timer);
  }, [playing, fps, advanceOneTick]);

  const handleCellClick3D = useCallback(
    (gx: number, gy: number) => {
      const s = simRef.current;
      if (paintTool === 'glider') {
        const glider: [number, number][] = [[0, 1], [1, 2], [2, 0], [2, 1], [2, 2]];
        for (const [dy, dx] of glider) {
          const nx = (gx + dx) % GRID_W;
          const ny = (gy + dy) % GRID_H;
          s.grid[ny * GRID_W + nx] |= 2;
        }
      } else if (paintTool === 'erase') {
        s.grid[gy * GRID_W + gx] = 0;
      } else {
        const bit = paintTool === 'N' ? 1 : paintTool === 'T' ? 2 : paintTool === 'F' ? 4 : 8;
        s.grid[gy * GRID_W + gx] |= bit;
      }
      s.ripples.push({
        x: gx,
        y: gy,
        colorMask: paintTool === 'F' ? 4 : paintTool === 'N' ? 1 : paintTool === 'B' ? 8 : 2,
        age: 0,
        maxAge: 5,
      });
      setHud((prev) => ({
        ...prev,
        pops: populations(s.grid),
        version: prev.version + 1,
      }));
    },
    [paintTool],
  );

  const currentAction = receipt.actions[hud.actionIdx];
  const currentClock = currentAction?.cost_after?.cells ?? receipt.clock.cells;
  const wakeWindow = receipt.actions.slice(Math.max(0, hud.actionIdx - 63), hud.actionIdx + 1);

  const visibleNodes3D: Node3D[] = useMemo(() => {
    const list: Node3D[] = [];
    for (let i = 0; i < Math.min(hud.revealed, receipt.nodes.length); i++) {
      const n = receipt.nodes[i];
      const pt = positions.get(n.id);
      if (pt) {
        list.push({
          id: n.id,
          parent: n.parent,
          x: pt[0],
          y: pt[1],
          mask: n.state || n.boundary || 8,
        });
      }
    }
    return list;
  }, [hud.revealed, positions, receipt.nodes]);

  const activeTipPos = currentAction ? (positions.get(currentAction.tip) ?? null) : null;

  const saveSnap = (explicitUrl?: string) => {
    const url = explicitUrl ?? threeRef.current?.captureFrame();
    if (!url) return;
    setCapturedSnaps((prev) => [{ id: `amoeba-${Date.now()}`, gen: hud.gen, url }, ...prev].slice(0, 8));
  };

  return (
    <div className="space-y-4">
      {/* Top Control Bar */}
      <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
        <div className="flex flex-wrap items-center justify-between gap-3">
          <div>
            <div className="flex items-center gap-2">
              <span className="inline-flex h-2 w-2 rounded-full bg-amber-400" />
              <h2 className="text-base font-semibold text-slate-100">
                Amoeba Hybrid Automaton 3D{' '}
                <span className="font-mono text-xs text-amber-400">pixels evolve</span>
              </h2>
            </div>
            <p className="mt-0.5 text-xs text-slate-400">
              Body compartments rise with information popcount (<code className="text-slate-300">Φ(C) ≥ C</code>); Conway gliders drift across the toroidal manifold around B predator halos.
            </p>
          </div>

          <div className="flex flex-wrap items-center gap-2">
            <button
              onClick={() => setPlaying((p) => !p)}
              className="inline-flex items-center gap-1.5 rounded-lg border border-amber-500/40 bg-amber-500/15 px-3 py-1.5 text-xs font-medium text-amber-200 transition hover:bg-amber-500/25"
            >
              {playing ? <Pause className="h-3.5 w-3.5" /> : <Play className="h-3.5 w-3.5" />}
              {playing ? 'Pause' : 'Play'}
            </button>
            <button
              onClick={() => {
                setPlaying(false);
                advanceOneTick();
              }}
              className="inline-flex items-center gap-1.5 rounded-lg border border-slate-700 bg-slate-800/70 px-2.5 py-1.5 text-xs font-medium text-slate-200 transition hover:bg-slate-700"
            >
              <SkipForward className="h-3.5 w-3.5" />
              Step
            </button>
            <button
              onClick={() => resetSim(seaGliders)}
              className="inline-flex items-center gap-1.5 rounded-lg border border-slate-700 bg-slate-800/70 px-2.5 py-1.5 text-xs font-medium text-slate-200 transition hover:bg-slate-700"
            >
              <RotateCcw className="h-3.5 w-3.5" />
              Reset
            </button>
            <button
              onClick={() => saveSnap()}
              className="inline-flex items-center gap-1.5 rounded-lg border border-emerald-500/40 bg-emerald-500/15 px-2.5 py-1.5 text-xs font-medium text-emerald-200 transition hover:bg-emerald-500/25"
            >
              <Camera className="h-3.5 w-3.5" />
              Capture
            </button>

            <div className="ml-1 flex items-center gap-2 rounded-lg border border-slate-800 bg-[#07090e] px-2.5 py-1 text-xs">
              <span className="text-slate-400">FPS</span>
              <input
                type="range"
                min={1}
                max={24}
                value={fps}
                onChange={(e) => setFps(Number(e.target.value))}
                className="w-16 accent-amber-400"
              />
              <span className="w-5 text-right font-mono text-amber-300">{fps}</span>
            </div>

            <div className="flex items-center gap-2 rounded-lg border border-slate-800 bg-[#07090e] px-2.5 py-1 text-xs">
              <span className="text-slate-400">Gliders</span>
              <input
                type="range"
                min={0}
                max={16}
                value={seaGliders}
                onChange={(e) => setSeaGliders(Number(e.target.value))}
                className="w-16 accent-emerald-400"
              />
              <span className="w-4 text-right font-mono text-emerald-300">{seaGliders}</span>
            </div>
          </div>
        </div>

        {/* Grow / Paint Sub-bar */}
        <div className="mt-3 flex flex-wrap items-center justify-between gap-3 border-t border-slate-800/70 pt-3 text-xs">
          <div className="flex flex-wrap items-center gap-2">
            <span className="text-slate-400">Click 3D sea to drop:</span>
            {([
              ['glider', 'T-Glider', 'border-emerald-500/40 bg-emerald-500/10 text-emerald-300'],
              ['B', 'B {8}', 'border-amber-500/40 bg-amber-500/10 text-amber-300'],
              ['T', 'T {2}', 'border-emerald-500/40 bg-emerald-500/10 text-emerald-300'],
              ['F', 'F {4}', 'border-rose-500/40 bg-rose-500/10 text-rose-300'],
              ['N', 'N {1}', 'border-blue-500/40 bg-blue-500/10 text-blue-300'],
              ['erase', 'Clear', 'border-slate-700 bg-slate-800/60 text-slate-300'],
            ] as const).map(([id, label, cls]) => (
              <button
                key={id}
                onClick={() => setPaintTool(id)}
                className={`rounded-md border px-2 py-1 font-mono transition ${
                  paintTool === id ? cls : 'border-slate-800 bg-[#07090e] text-slate-400 hover:text-slate-200'
                }`}
              >
                {label}
              </button>
            ))}
          </div>

          <div className="flex flex-wrap items-center gap-2">
            <label className="flex items-center gap-1.5 text-slate-400">
              <span>Steps</span>
              <input
                type="number"
                min={2}
                max={32}
                value={growSteps}
                onChange={(e) => setGrowSteps(Math.max(1, Math.min(32, Number(e.target.value) || 8)))}
                className="w-14 rounded border border-slate-700 bg-[#07090e] px-2 py-1 font-mono text-slate-100"
              />
            </label>
            <label className="flex items-center gap-1.5 text-slate-400">
              <span>Mask</span>
              <select
                value={sourceMask}
                onChange={(e) => setSourceMask(Number(e.target.value))}
                className="rounded border border-slate-700 bg-[#07090e] px-2 py-1 font-mono text-slate-100"
              >
                {Array.from({ length: 16 }, (_, m) => (
                  <option key={m} value={m}>
                    {m} {maskToSetString(m)}
                  </option>
                ))}
              </select>
            </label>
            <label className="flex cursor-pointer items-center gap-1.5 text-slate-300">
              <input
                type="checkbox"
                checked={vgiAttached}
                onChange={(e) => setVgiAttached(e.target.checked)}
                className="accent-amber-400"
              />
              <span>VGI</span>
            </label>
            <label className="flex items-center gap-1.5 text-slate-400">
              <span>CA/act</span>
              <select
                value={perAction}
                onChange={(e) => setPerAction(Number(e.target.value))}
                className="rounded border border-slate-700 bg-[#07090e] px-1.5 py-1 font-mono text-slate-100"
              >
                {[1, 2, 3, 4].map((k) => (
                  <option key={k} value={k}>
                    {k}×
                  </option>
                ))}
              </select>
            </label>
            <button
              onClick={() => onGenerateRun(synthesizeOrganismRun(growSteps, sourceMask, vgiAttached))}
              className="inline-flex items-center gap-1.5 rounded-lg border border-amber-500/50 bg-amber-500/20 px-2.5 py-1 font-medium text-amber-200 transition hover:bg-amber-500/30"
            >
              <Sparkles className="h-3.5 w-3.5" />
              Grow New Run
            </button>
          </div>
        </div>
      </div>

      {/* Main Grid: 3D Viewport + Telemetry */}
      <div className="grid grid-cols-1 gap-4 lg:grid-cols-12">
        <div className="space-y-3 lg:col-span-8">
          <div className="overflow-hidden rounded-xl border border-slate-800/80 bg-[#07090e] p-3">
            <Organism3DCanvas
              ref={threeRef}
              W={GRID_W}
              H={GRID_H}
              grid={simRef.current.grid}
              body={simRef.current.body}
              nodes={visibleNodes3D}
              activeTipPos={activeTipPos}
              beams={simRef.current.beams}
              ripples={simRef.current.ripples}
              dataVersion={hud.version}
              topology={topology}
              onTopologyChange={setTopology}
              onCellClick={handleCellClick3D}
              onCaptureFrame={(url) => saveSnap(url)}
              heightClass="h-[450px]"
              accentLabel={`AMOEBA 3D · ${GRID_W}×${GRID_H} hybrid CA`}
            />

            {/* Status Line matching pixels.py */}
            <div className="mt-2.5 flex flex-wrap items-center justify-between gap-2 rounded-lg border border-slate-800/80 bg-[#0d111a] px-3 py-2 font-mono text-[11px] text-slate-300">
              <div className="flex flex-wrap items-center gap-x-4 gap-y-1">
                <span>
                  <span className="text-slate-500">run </span>
                  <span className="text-slate-200">{receipt.label ?? 'active'}</span>
                </span>
                <span>
                  <span className="text-slate-500">action </span>
                  <span className="text-amber-300">
                    {Math.min(hud.actionIdx + 1, receipt.actions.length)}/{receipt.actions.length}
                  </span>
                </span>
                <span>
                  <span className="text-slate-500">gen </span>
                  <span className="text-slate-200">{hud.gen}</span>
                </span>
                <span>
                  <span className="text-slate-500">molts </span>
                  <span className="text-cyan-300">{hud.molts}</span>
                </span>
                <span>
                  <span className="text-slate-500">tip </span>
                  <span className="text-white">{currentAction?.tip ?? 0}</span>
                </span>
              </div>
              <span
                className={`rounded px-1.5 py-0.5 text-[10px] font-semibold uppercase ${
                  hud.idle
                    ? 'bg-amber-500/15 text-amber-300'
                    : 'bg-emerald-500/15 text-emerald-300'
                }`}
              >
                {hud.idle ? 'idle · hungry (sea drifting)' : 'growing'}
              </span>
            </div>

            {capturedSnaps.length > 0 && (
              <div className="mt-2.5 flex items-center gap-2 overflow-x-auto rounded-lg border border-slate-800 bg-[#0d111a] p-2">
                {capturedSnaps.map((snap) => (
                  <div key={snap.id} className="relative shrink-0 overflow-hidden rounded border border-slate-700">
                    <img src={snap.url} alt={`gen ${snap.gen}`} className="h-14 w-24 object-cover" />
                    <div className="absolute inset-x-0 bottom-0 flex items-center justify-between bg-black/75 px-1 py-0.5 font-mono text-[9px] text-slate-200">
                      <span>g{snap.gen}</span>
                      <div className="flex items-center gap-1">
                        <a href={snap.url} download={`amoeba-gen-${snap.gen}.png`} className="hover:text-emerald-300">
                          <Download className="h-2.5 w-2.5" />
                        </a>
                        <button
                          onClick={() => setCapturedSnaps((p) => p.filter((x) => x.id !== snap.id))}
                          className="hover:text-rose-300"
                        >
                          <Trash2 className="h-2.5 w-2.5" />
                        </button>
                      </div>
                    </div>
                  </div>
                ))}
              </div>
            )}
          </div>

          {/* 64-cell FDE Instruction Clock Membrane & 4-Track Action Wake */}
          <div className="grid grid-cols-1 gap-3 md:grid-cols-2">
            <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-3">
              <div className="mb-2 flex items-center justify-between text-xs">
                <span className="font-medium text-slate-200">64-Cell FDE Clock Membrane</span>
                <span className="font-mono text-[11px] text-slate-400">
                  opt {receipt.learner.optimizer_clock}
                </span>
              </div>
              <div className="grid grid-cols-16 gap-1">
                {currentClock.slice(0, 64).map((cell, idx) => (
                  <div
                    key={idx}
                    title={`clock[${idx}] = [${cell[0]},${cell[1]}] (${fdeLabel(cell)})`}
                    className="h-2.5 rounded-[2px] transition-colors"
                    style={{ backgroundColor: fdeHex(cell) }}
                  />
                ))}
              </div>
            </div>

            <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-3">
              <div className="mb-2 flex items-center justify-between text-xs">
                <span className="font-medium text-slate-200">Action Wake Tracks</span>
                <span className="font-mono text-[11px] text-slate-400">
                  change · novelty · fidelity · judgment
                </span>
              </div>
              <div className="space-y-1">
                {(['change', 'novelty', 'fidelity', 'judgment'] as const).map((track) => (
                  <div key={track} className="flex items-center gap-2">
                    <span className="w-14 font-mono text-[10px] text-slate-400">{track}</span>
                    <div className="flex flex-1 gap-[1px] overflow-hidden rounded bg-[#07090e] p-0.5">
                      {wakeWindow.map((a, i) => (
                        <div
                          key={i}
                          className="h-2 flex-1 rounded-[1px]"
                          style={{ backgroundColor: fdeHex(a[track]) }}
                          title={`act ${a.id ?? i} ${track}: ${fdeLabel(a[track])}`}
                        />
                      ))}
                    </div>
                  </div>
                ))}
              </div>
            </div>
          </div>
        </div>

        {/* Right Telemetry Column */}
        <div className="space-y-3 lg:col-span-4">
          <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
            <div className="mb-3 flex items-center justify-between">
              <div className="flex items-center gap-1.5 text-xs font-semibold text-slate-200">
                <Activity className="h-3.5 w-3.5 text-amber-400" />
                Sea + Body Populations
              </div>
              <span className="font-mono text-[11px] text-slate-400">
                colony {hud.revealed}/{receipt.nodes.length}
              </span>
            </div>
            <div className="space-y-2">
              {ATOMS.map((atom, idx) => {
                const count = hud.pops[idx];
                const pct = Math.min(100, (count / (GRID_W * GRID_H)) * 100 * 3);
                return (
                  <div key={atom.label} className="space-y-1">
                    <div className="flex items-center justify-between font-mono text-xs">
                      <span className="flex items-center gap-1.5">
                        <span
                          className="inline-block h-2.5 w-2.5 rounded-sm"
                          style={{ backgroundColor: atom.hex }}
                        />
                        <span className="text-slate-200">{atom.label}</span>
                        <span className="text-[10px] text-slate-500">({atom.meaning})</span>
                      </span>
                      <span className="text-slate-200">{count}</span>
                    </div>
                    <div className="h-1.5 overflow-hidden rounded-full bg-slate-900">
                      <div
                        className="h-full rounded-full transition-all duration-150"
                        style={{ width: `${Math.max(count > 0 ? 2 : 0, pct)}%`, backgroundColor: atom.hex }}
                      />
                    </div>
                  </div>
                );
              })}
            </div>
          </div>

          <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
            <div className="mb-3 flex items-center justify-between">
              <div className="flex items-center gap-1.5 text-xs font-semibold text-slate-200">
                <Zap className="h-3.5 w-3.5 text-emerald-400" />
                Active Pseudopod Step
              </div>
              <span className="font-mono text-[11px] text-slate-400">
                frontier {receipt.frontier.length}
              </span>
            </div>

            {currentAction ? (
              <div className="space-y-3 text-xs">
                <div className="grid grid-cols-2 gap-2 font-mono">
                  <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2">
                    <div className="text-[10px] text-slate-500">ACTING TIP</div>
                    <div className="mt-0.5 text-sm font-semibold text-white">
                      node #{currentAction.tip}
                    </div>
                  </div>
                  <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2">
                    <div className="text-[10px] text-slate-500">RULE</div>
                    <div className="mt-0.5 text-sm font-semibold text-amber-300">
                      {TRANSFORMATION_OPS[currentAction.rule]?.name ?? `rule_${currentAction.rule}`}
                    </div>
                  </div>
                </div>

                <div className="grid grid-cols-4 gap-1.5 font-mono text-[11px]">
                  {(['change', 'novelty', 'fidelity', 'judgment'] as const).map((k) => {
                    const pair = currentAction[k];
                    const lbl = fdeLabel(pair);
                    const hex = fdeHex(pair);
                    return (
                      <div
                        key={k}
                        className="rounded-lg border border-slate-800 bg-[#07090e] p-2 text-center"
                      >
                        <div className="text-[9px] uppercase text-slate-500">{k}</div>
                        <div className="mt-0.5 font-semibold" style={{ color: hex }}>
                          {lbl}
                        </div>
                        <div className="text-[9px] text-slate-500">
                          [{pair[0]},{pair[1]}]
                        </div>
                      </div>
                    );
                  })}
                </div>

                <div className="rounded-lg border border-slate-800/80 bg-[#07090e] p-2.5 font-mono text-[11px] text-slate-400">
                  <div>
                    molts: <span className="text-cyan-300">{hud.molts}</span> · ripples:{' '}
                    <span className="text-indigo-300">{hud.ripplesCount}</span>
                  </div>
                  <div className="mt-1 text-[10px] text-slate-500">
                    Every newborn compartment has parent == acting tip; B-regions consume adjacent T/F gliders.
                  </div>
                </div>
              </div>
            ) : (
              <div className="text-xs text-slate-400">No actions in this receipt.</div>
            )}
          </div>
        </div>
      </div>
    </div>
  );
};
