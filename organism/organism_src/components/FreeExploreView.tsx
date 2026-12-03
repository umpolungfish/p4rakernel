import React, { useCallback, useEffect, useRef, useState } from 'react';
import {
  BookmarkPlus,
  Camera,
  Compass,
  Download,
  Flame,
  Image as ImageIcon,
  Pause,
  Play,
  RotateCcw,
  SkipForward,
  Sparkles,
  Trash2,
  X,
  Zap,
} from 'lucide-react';
import {
  ConstructionKind,
  DiscoveredConstruction,
  ExplorerState,
  cloneExplorerState,
  createExplorerState,
  explorerToReceipt,
  injectPerturbation,
  stepExplorer,
} from '../lib/explorerEngine';
import { OrganismReturn } from '../lib/organismReceipt';
import {
  TRANSFORMATION_OPS,
  fdeHex,
  fdeLabel,
  maskToSetString,
} from '../lib/sixteen3';
import {
  Organism3DCanvas,
  Organism3DHandle,
  Topology3DMode,
} from './Organism3DCanvas';

interface FreeExploreViewProps {
  onSnapshotReceipt: (receipt: OrganismReturn) => void;
}

interface CapturedFrame {
  id: string;
  tick: number;
  kind: ConstructionKind;
  topology: Topology3DMode;
  reason: 'manual' | 'discovery' | 'molt';
  title: string;
  expression: string;
  dataUrl: string;
  snapshot: ExplorerState;
  capturedAt: string;
}

const KIND_META: Record<ConstructionKind, { label: string; badge: string; color: string }> = {
  'trilattice-reentry': {
    label: 'Trilattice Re-entry',
    badge: 'text-amber-300 border-amber-500/40 bg-amber-500/15',
    color: '#f59e0b',
  },
  'ca-rule-synthesis': {
    label: 'CA Law Synthesis',
    badge: 'text-emerald-300 border-emerald-500/40 bg-emerald-500/15',
    color: '#22c55e',
  },
  'prime-torus-sic': {
    label: 'Prime-Torus SIC',
    badge: 'text-cyan-300 border-cyan-500/40 bg-cyan-500/15',
    color: '#06b6d4',
  },
  'source-braid-horn': {
    label: 'Source-Braid Horn',
    badge: 'text-purple-300 border-purple-500/40 bg-purple-500/15',
    color: '#a855f7',
  },
};

export const FreeExploreView: React.FC<FreeExploreViewProps> = ({ onSnapshotReceipt }) => {
  const threeRef = useRef<Organism3DHandle | null>(null);
  const [state, setState] = useState<ExplorerState>(() => createExplorerState(88, 52));
  const [playing, setPlaying] = useState(true);
  const [fps, setFps] = useState(7);
  const [injectMask, setInjectMask] = useState(8);
  const [topology, setTopology] = useState<Topology3DMode>('torus');
  const [snapshotFlash, setSnapshotFlash] = useState(false);

  // Live Gallery of Captured Frames
  const [autoCapture, setAutoCapture] = useState(true);
  const [gallery, setGallery] = useState<CapturedFrame[]>([]);
  const [previewFrame, setPreviewFrame] = useState<CapturedFrame | null>(null);

  const prevCountsRef = useRef({ discoveries: 0, molts: 0, tick: 0 });
  const stateRef = useRef(state);
  stateRef.current = state;

  const captureCurrentFrame = useCallback(
    (
      reason: 'manual' | 'discovery' | 'molt',
      targetState: ExplorerState,
      explicitDataUrl?: string,
    ) => {
      const dataUrl = explicitDataUrl ?? threeRef.current?.captureFrame();
      if (!dataUrl) return;
      const latestEv = targetState.recentEvents[0];
      const latestDisc = targetState.discoveries[0];
      const title =
        reason === 'discovery' && latestDisc
          ? latestDisc.title
          : reason === 'molt'
            ? `Molt #${targetState.molts} · ${KIND_META[targetState.activeKind].label}`
            : `Tick #${targetState.tick} · ${KIND_META[targetState.activeKind].label}`;

      const frame: CapturedFrame = {
        id: `frame-${targetState.tick}-${Date.now()}`,
        tick: targetState.tick,
        kind: targetState.activeKind,
        topology,
        reason,
        title,
        expression: latestEv?.expression ?? 'Initial seed',
        dataUrl,
        snapshot: cloneExplorerState(targetState),
        capturedAt: new Date().toLocaleTimeString(),
      };

      setGallery((prev) => [frame, ...prev].slice(0, 24));
    },
    [topology],
  );

  const stepOnce = useCallback(() => {
    setState((prev) => stepExplorer(prev));
  }, []);

  useEffect(() => {
    if (!playing) return;
    const ms = Math.max(45, Math.round(1000 / fps));
    const timer = window.setInterval(stepOnce, ms);
    return () => window.clearInterval(timer);
  }, [playing, fps, stepOnce]);

  // Auto-capture into live gallery right after a new discovery or molt renders
  useEffect(() => {
    const prev = prevCountsRef.current;
    const hasNewDiscovery = state.discoveries.length > prev.discoveries;
    const hasNewMolt = state.molts > prev.molts;
    prevCountsRef.current = {
      discoveries: state.discoveries.length,
      molts: state.molts,
      tick: state.tick,
    };
    if (!autoCapture || state.tick === 0) return;
    if (hasNewDiscovery || hasNewMolt) {
      const raf = window.requestAnimationFrame(() => {
        captureCurrentFrame(hasNewDiscovery ? 'discovery' : 'molt', stateRef.current);
      });
      return () => window.cancelAnimationFrame(raf);
    }
  }, [state.discoveries.length, state.molts, state.tick, autoCapture, captureCurrentFrame]);

  const handleCellClick3D = useCallback(
    (gx: number, gy: number) => {
      setState((prev) => {
        const nextGrid = new Uint8Array(prev.grid);
        for (let dy = -1; dy <= 1; dy++) {
          for (let dx = -1; dx <= 1; dx++) {
            const nx = (gx + dx + prev.W) % prev.W;
            const ny = (gy + dy + prev.H) % prev.H;
            nextGrid[ny * prev.W + nx] |= injectMask;
          }
        }
        return {
          ...prev,
          grid: nextGrid,
          ripples: [
            ...prev.ripples,
            { x: gx, y: gy, colorMask: injectMask || 8, age: 0, maxAge: 6 },
          ],
        };
      });
    },
    [injectMask],
  );

  const applyDiscovery = (disc: DiscoveredConstruction) => {
    setState((prev) => ({
      ...prev,
      activeKind: disc.kind,
      lockedKind: prev.autonomous ? null : disc.kind,
      program: disc.program ? disc.program.map((p) => ({ ...p })) : prev.program,
      caRule: disc.caRule ? { ...disc.caRule } : prev.caRule,
      ripples: [
        ...prev.ripples,
        {
          x: prev.nodes[prev.activeTipId]?.x ?? Math.floor(prev.W / 2),
          y: prev.nodes[prev.activeTipId]?.y ?? Math.floor(prev.H / 2),
          colorMask: disc.mask || 8,
          age: 0,
          maxAge: 7,
        },
      ],
    }));
  };

  const restoreCapturedFrame = (frame: CapturedFrame) => {
    const restored = cloneExplorerState(frame.snapshot);
    prevCountsRef.current = {
      discoveries: restored.discoveries.length,
      molts: restored.molts,
      tick: restored.tick,
    };
    setState(restored);
    setTopology(frame.topology);
    setPlaying(false);
    setPreviewFrame(null);
  };

  const latestEvent = state.recentEvents[0];
  const kindMeta = KIND_META[state.activeKind];
  const tipNode = state.nodes[state.activeTipId];

  return (
    <div className="space-y-4">
      {/* Control Header */}
      <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
        <div className="flex flex-wrap items-center justify-between gap-3">
          <div>
            <div className="flex items-center gap-2">
              <Sparkles className="h-4 w-4 text-amber-400" />
              <h2 className="text-base font-semibold text-slate-100">
                Free Exploration 3D{' '}
                <span className="font-mono text-xs text-amber-400">
                  toroidal &amp; stratified synthesis
                </span>
              </h2>
            </div>
            <p className="mt-0.5 text-xs text-slate-400">
              Every voxel elevation, geodesic beam, and 3D ripple is the live output of the operation just executed on the periodic lattice.
            </p>
          </div>

          <div className="flex flex-wrap items-center gap-2">
            <button
              onClick={() => setPlaying((p) => !p)}
              className="inline-flex items-center gap-1.5 rounded-lg border border-amber-500/40 bg-amber-500/15 px-3 py-1.5 text-xs font-medium text-amber-200 transition hover:bg-amber-500/25"
            >
              {playing ? <Pause className="h-3.5 w-3.5" /> : <Play className="h-3.5 w-3.5" />}
              {playing ? 'Pause' : 'Explore'}
            </button>
            <button
              onClick={() => {
                setPlaying(false);
                stepOnce();
              }}
              className="inline-flex items-center gap-1.5 rounded-lg border border-slate-700 bg-slate-800/70 px-2.5 py-1.5 text-xs font-medium text-slate-200 transition hover:bg-slate-700"
            >
              <SkipForward className="h-3.5 w-3.5" />
              Step
            </button>
            <button
              onClick={() => {
                const fresh = createExplorerState(88, 52);
                prevCountsRef.current = { discoveries: 0, molts: 0, tick: 0 };
                setState(fresh);
              }}
              className="inline-flex items-center gap-1.5 rounded-lg border border-slate-700 bg-slate-800/70 px-2.5 py-1.5 text-xs font-medium text-slate-200 transition hover:bg-slate-700"
            >
              <RotateCcw className="h-3.5 w-3.5" />
              Reset
            </button>
            <button
              onClick={() => captureCurrentFrame('manual', state)}
              className="inline-flex items-center gap-1.5 rounded-lg border border-emerald-500/40 bg-emerald-500/15 px-3 py-1.5 text-xs font-medium text-emerald-200 transition hover:bg-emerald-500/25"
            >
              <Camera className="h-3.5 w-3.5" />
              Capture Frame
            </button>
            <button
              onClick={() => {
                onSnapshotReceipt(explorerToReceipt(state));
                setSnapshotFlash(true);
                window.setTimeout(() => setSnapshotFlash(false), 1500);
              }}
              className="inline-flex items-center gap-1.5 rounded-lg border border-cyan-500/40 bg-cyan-500/15 px-3 py-1.5 text-xs font-medium text-cyan-200 transition hover:bg-cyan-500/25"
            >
              <BookmarkPlus className="h-3.5 w-3.5" />
              {snapshotFlash ? 'Saved to Receipt!' : 'Export Receipt'}
            </button>
          </div>
        </div>

        {/* Construction Selection & Exploration Parameters */}
        <div className="mt-3 flex flex-wrap items-center justify-between gap-3 border-t border-slate-800/70 pt-3 text-xs">
          <div className="flex flex-wrap items-center gap-1.5">
            <button
              onClick={() =>
                setState((p) => ({ ...p, autonomous: true, lockedKind: null }))
              }
              className={`rounded-lg border px-2.5 py-1 font-medium transition ${
                state.autonomous && !state.lockedKind
                  ? 'border-amber-500/50 bg-amber-500/20 text-amber-200'
                  : 'border-slate-800 bg-[#07090e] text-slate-400 hover:text-slate-200'
              }`}
            >
              Autonomous Free-Roam
            </button>
            {(Object.keys(KIND_META) as ConstructionKind[]).map((k) => {
              const meta = KIND_META[k];
              const focused = state.lockedKind === k;
              return (
                <button
                  key={k}
                  onClick={() =>
                    setState((p) => ({
                      ...p,
                      autonomous: false,
                      lockedKind: k,
                      activeKind: k,
                    }))
                  }
                  className={`rounded-lg border px-2.5 py-1 font-mono text-[11px] transition ${
                    focused
                      ? meta.badge
                      : 'border-slate-800 bg-[#07090e] text-slate-400 hover:text-slate-200'
                  }`}
                >
                  {meta.label}
                </button>
              );
            })}
          </div>

          <div className="flex flex-wrap items-center gap-3">
            <label className="flex cursor-pointer items-center gap-1.5 text-slate-300">
              <input
                type="checkbox"
                checked={autoCapture}
                onChange={(e) => setAutoCapture(e.target.checked)}
                className="accent-emerald-400"
              />
              <span>Auto-capture discoveries</span>
            </label>

            <div className="flex items-center gap-1.5">
              <span className="text-slate-400">Curiosity</span>
              <input
                type="range"
                min={10}
                max={100}
                value={Math.round(state.curiosity * 100)}
                onChange={(e) =>
                  setState((p) => ({ ...p, curiosity: Number(e.target.value) / 100 }))
                }
                className="w-16 accent-amber-400"
              />
              <span className="w-8 font-mono text-amber-300">
                {Math.round(state.curiosity * 100)}%
              </span>
            </div>

            <div className="flex items-center gap-1.5">
              <span className="text-slate-400">FPS</span>
              <input
                type="range"
                min={1}
                max={18}
                value={fps}
                onChange={(e) => setFps(Number(e.target.value))}
                className="w-16 accent-emerald-400"
              />
              <span className="w-4 font-mono text-emerald-300">{fps}</span>
            </div>
          </div>
        </div>
      </div>

      {/* Main 3D Viewport + Live Machinery & Execution Tape */}
      <div className="grid grid-cols-1 gap-4 lg:grid-cols-12">
        <div className="space-y-3 lg:col-span-8">
          <div className="rounded-xl border border-slate-800/80 bg-[#07090e] p-3">
            <Organism3DCanvas
              ref={threeRef}
              W={state.W}
              H={state.H}
              grid={state.grid}
              body={state.body}
              nodes={state.nodes}
              activeTipPos={tipNode ? [tipNode.x, tipNode.y] : null}
              beams={state.beams}
              ripples={state.ripples}
              dataVersion={state.tick * 100 + state.ripples.length}
              topology={topology}
              onTopologyChange={setTopology}
              onCellClick={handleCellClick3D}
              onCaptureFrame={(url) => captureCurrentFrame('manual', state, url)}
              heightClass="h-[480px]"
              accentLabel={`3D ${topology === 'torus' ? 'HORN TORUS (R=r)' : topology.toUpperCase()} · ${state.W}×${state.H} periodic lattice`}
            />

            {/* Direct Operation-to-3D Readout */}
            <div className="mt-2.5 rounded-lg border border-slate-800 bg-[#0d111a] p-2.5 font-mono text-[11px]">
              <div className="flex flex-wrap items-center justify-between gap-2">
                <span className={`rounded border px-2 py-0.5 text-[10px] font-semibold ${kindMeta.badge}`}>
                  {kindMeta.label}
                </span>
                <span className="text-slate-400">
                  tick <span className="text-slate-100">{state.tick}</span> · colony{' '}
                  <span className="text-emerald-300">{state.nodes.length}</span> · discoveries{' '}
                  <span className="text-amber-300">{state.discoveries.length}</span> · molts{' '}
                  <span className="text-cyan-300">{state.molts}</span>
                </span>
              </div>
              {latestEvent && (
                <div className="mt-2 flex flex-wrap items-center justify-between gap-2 border-t border-slate-800/80 pt-2">
                  <span className="text-slate-200">{latestEvent.expression}</span>
                  <span className="text-cyan-300">→ {latestEvent.effect}</span>
                </div>
              )}
            </div>

            {/* Perturbation & Click Injection Tools */}
            <div className="mt-2.5 flex flex-wrap items-center justify-between gap-2 text-xs">
              <div className="flex flex-wrap items-center gap-1.5">
                <span className="font-mono text-[11px] text-slate-400">3D Click brush:</span>
                {[8, 2, 4, 1, 6, 15].map((m) => (
                  <button
                    key={m}
                    onClick={() => setInjectMask(m)}
                    className={`rounded border px-2 py-0.5 font-mono text-[11px] transition ${
                      injectMask === m
                        ? 'border-amber-400 bg-amber-500/20 text-amber-200'
                        : 'border-slate-800 bg-[#0d111a] text-slate-400 hover:text-slate-200'
                    }`}
                  >
                    {maskToSetString(m)}
                  </button>
                ))}
              </div>

              <div className="flex flex-wrap items-center gap-1.5">
                <button
                  onClick={() => setState((p) => injectPerturbation(p, 'b-shock'))}
                  className="inline-flex items-center gap-1 rounded border border-amber-500/40 bg-amber-500/10 px-2 py-1 font-mono text-[11px] text-amber-300 hover:bg-amber-500/20"
                >
                  <Zap className="h-3 w-3" />
                  B-Shock
                </button>
                <button
                  onClick={() => setState((p) => injectPerturbation(p, 'neg-flip'))}
                  className="inline-flex items-center gap-1 rounded border border-purple-500/40 bg-purple-500/10 px-2 py-1 font-mono text-[11px] text-purple-300 hover:bg-purple-500/20"
                >
                  FOUR ¬-Flip
                </button>
                <button
                  onClick={() => setState((p) => injectPerturbation(p, 'molt'))}
                  className="inline-flex items-center gap-1 rounded border border-cyan-500/40 bg-cyan-500/10 px-2 py-1 font-mono text-[11px] text-cyan-300 hover:bg-cyan-500/20"
                >
                  <Flame className="h-3 w-3" />
                  Molt
                </button>
              </div>
            </div>
          </div>
        </div>

        {/* Right Column: Live Construction Machinery + Operation Tape */}
        <div className="space-y-3 lg:col-span-4">
          {/* Active Internal Machinery */}
          <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
            <div className="mb-2.5 flex items-center justify-between">
              <div className="flex items-center gap-1.5 text-xs font-semibold text-slate-200">
                <Compass className="h-3.5 w-3.5 text-amber-400" />
                Live Machinery State
              </div>
              <span className="font-mono text-[10px] text-slate-400">
                stagnation {state.stagnation}/5
              </span>
            </div>

            {state.activeKind === 'trilattice-reentry' && (
              <div className="space-y-2 font-mono text-xs">
                <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2.5 text-amber-200">
                  {state.program
                    .map((p) => {
                      const op = TRANSFORMATION_OPS[p.opId] ?? TRANSFORMATION_OPS[0];
                      return op.id === 6 ? '¬' : `${op.name}(${maskToSetString(p.operand)})`;
                    })
                    .join(' ∘ ')}
                </div>
                <div className="grid grid-cols-8 gap-1">
                  {Array.from({ length: 16 }, (_, x) => {
                    let y = x;
                    for (const step of state.program) {
                      y = (TRANSFORMATION_OPS[step.opId] ?? TRANSFORMATION_OPS[0]).fn(y, step.operand);
                    }
                    const isFp = x === y;
                    return (
                      <div
                        key={x}
                        className={`rounded border p-1 text-center text-[10px] ${
                          isFp
                            ? 'border-amber-400/60 bg-amber-500/20 text-amber-200'
                            : 'border-slate-800 bg-[#07090e] text-slate-400'
                        }`}
                        title={`${x} -> ${y}`}
                      >
                        {x.toString(16)}→{y.toString(16)}
                      </div>
                    );
                  })}
                </div>
              </div>
            )}

            {state.activeKind === 'ca-rule-synthesis' && (
              <div className="grid grid-cols-2 gap-2 font-mono text-xs">
                <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2">
                  <div className="text-[10px] text-slate-500">ACTIVE CA GENOME</div>
                  <div className="mt-0.5 text-emerald-300">{state.caRule.name}</div>
                </div>
                <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2">
                  <div className="text-[10px] text-slate-500">LIVE CELL DELTA</div>
                  <div className="mt-0.5 text-slate-100">{state.lastDeltaCells} cells/tick</div>
                </div>
                <div className="col-span-2 rounded-lg border border-slate-800 bg-[#07090e] p-2 text-[11px] text-slate-300">
                  B←T coupling: <span className="text-amber-300">{state.caRule.coupleBfromT ? 'on' : 'off'}</span> · F←N:{' '}
                  <span className="text-rose-300">{state.caRule.coupleFfromN ? 'on' : 'off'}</span> · retentive:{' '}
                  <span className="text-cyan-300">{state.caRule.retentive ? 'yes' : 'no'}</span>
                </div>
              </div>
            )}

            {state.activeKind === 'prime-torus-sic' && (
              <div className="grid grid-cols-2 gap-2 font-mono text-xs">
                <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2">
                  <div className="text-[10px] text-slate-500">TORUS POINT mod {state.torus.modulus}</div>
                  <div className="mt-0.5 text-cyan-300">({state.torus.point.join(', ')})</div>
                </div>
                <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2">
                  <div className="text-[10px] text-slate-500">RE-ENTRY · CONJUGATIONS</div>
                  <div className="mt-0.5 text-amber-300">
                    {maskToSetString(state.torus.reentryMask)} · {state.torus.conjugations}
                  </div>
                </div>
              </div>
            )}

            {state.activeKind === 'source-braid-horn' && (
              <div className="grid grid-cols-2 gap-2 font-mono text-xs">
                <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2">
                  <div className="text-[10px] text-slate-500">TARGET N</div>
                  <div className="mt-0.5 text-purple-300">{state.horn.targetN}</div>
                </div>
                <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2">
                  <div className="text-[10px] text-slate-500">PROBE (u, v)</div>
                  <div className="mt-0.5 text-slate-100">
                    ({state.horn.u + state.horn.cursor}, {state.horn.v})
                  </div>
                </div>
              </div>
            )}
          </div>

          {/* Real-Time Operation Execution Tape */}
          <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
            <div className="mb-2 flex items-center justify-between">
              <span className="text-xs font-semibold text-slate-200">
                Real-Time Operation Execution Tape
              </span>
              <span className="font-mono text-[10px] text-slate-500">newest first</span>
            </div>
            <div className="max-h-80 space-y-1.5 overflow-y-auto pr-1 font-mono text-[11px]">
              {state.recentEvents.map((ev) => (
                <div
                  key={ev.tick}
                  className="rounded-lg border border-slate-800/80 bg-[#07090e] px-2.5 py-2"
                >
                  <div className="flex items-center justify-between gap-2">
                    <span className="text-slate-400">
                      #{ev.tick} · tip {ev.tipId}
                      {ev.mutated && (
                        <span className="ml-1.5 rounded bg-amber-500/20 px-1 text-[9px] text-amber-300">
                          MUTATED
                        </span>
                      )}
                    </span>
                    <span
                      className="rounded px-1.5 py-0.5 text-[10px] font-semibold"
                      style={{
                        color: fdeHex(ev.judgment),
                        backgroundColor: `${fdeHex(ev.judgment)}18`,
                      }}
                    >
                      {fdeLabel(ev.judgment)}
                    </span>
                  </div>
                  <div className="mt-1 text-slate-200">{ev.expression}</div>
                  <div className="mt-0.5 text-[10px] text-slate-400">↳ {ev.effect}</div>
                </div>
              ))}
              {state.recentEvents.length === 0 && (
                <div className="py-6 text-center text-slate-500">
                  Press Explore or Step to start live synthesis.
                </div>
              )}
            </div>
          </div>
        </div>
      </div>

      {/* Live Gallery of Captured 3D Frames */}
      <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
        <div className="mb-3 flex flex-wrap items-center justify-between gap-2">
          <div className="flex items-center gap-2">
            <ImageIcon className="h-4 w-4 text-emerald-400" />
            <div>
              <h3 className="text-sm font-semibold text-slate-100">
                Live Gallery of Captured Frames ({gallery.length})
              </h3>
              <p className="text-xs text-slate-400">
                3D snapshots captured manually or automatically on discoveries &amp; molts. Click any frame to inspect, download PNG, or restore that exact organism state.
              </p>
            </div>
          </div>
          {gallery.length > 0 && (
            <button
              onClick={() => setGallery([])}
              className="inline-flex items-center gap-1 rounded-lg border border-slate-800 bg-[#07090e] px-2.5 py-1 font-mono text-[11px] text-slate-400 hover:text-rose-300"
            >
              <Trash2 className="h-3 w-3" />
              Clear Gallery
            </button>
          )}
        </div>

        {gallery.length === 0 ? (
          <div className="rounded-xl border border-dashed border-slate-800 bg-[#07090e] p-6 text-center font-mono text-xs text-slate-500">
            Click &ldquo;Capture Frame&rdquo; or let Auto-capture snapshot upcoming discoveries and molts.
          </div>
        ) : (
          <div className="grid grid-cols-1 gap-3 sm:grid-cols-2 lg:grid-cols-4">
            {gallery.map((frame) => {
              const meta = KIND_META[frame.kind];
              return (
                <div
                  key={frame.id}
                  className="group overflow-hidden rounded-xl border border-slate-800 bg-[#07090e] transition hover:border-amber-500/40"
                >
                  <button
                    onClick={() => setPreviewFrame(frame)}
                    className="relative block aspect-video w-full overflow-hidden bg-black text-left"
                  >
                    <img
                      src={frame.dataUrl}
                      alt={frame.title}
                      className="h-full w-full object-cover transition duration-300 group-hover:scale-105"
                    />
                    <span className="absolute left-2 top-2 rounded bg-[#07090e]/85 px-1.5 py-0.5 font-mono text-[10px] text-slate-200">
                      #{frame.tick} · {frame.topology}
                    </span>
                    <span className="absolute right-2 top-2 rounded bg-amber-500/25 px-1.5 py-0.5 font-mono text-[9px] uppercase text-amber-200">
                      {frame.reason}
                    </span>
                  </button>

                  <div className="p-2.5">
                    <div className="flex items-center justify-between gap-1">
                      <span className={`rounded border px-1.5 py-0.5 font-mono text-[9px] ${meta.badge}`}>
                        {meta.label}
                      </span>
                      <span className="font-mono text-[10px] text-slate-500">{frame.capturedAt}</span>
                    </div>
                    <div className="mt-1.5 truncate text-xs font-medium text-slate-100">
                      {frame.title}
                    </div>
                    <div className="mt-2 flex items-center justify-between gap-1.5">
                      <button
                        onClick={() => restoreCapturedFrame(frame)}
                        className="flex-1 rounded border border-cyan-500/35 bg-cyan-500/10 py-1 font-mono text-[10px] text-cyan-200 transition hover:bg-cyan-500/20"
                      >
                        Restore State
                      </button>
                      <a
                        href={frame.dataUrl}
                        download={`organism-tick-${frame.tick}.png`}
                        className="rounded border border-slate-800 bg-[#0d111a] p-1 text-slate-400 hover:text-slate-100"
                        title="Download PNG"
                      >
                        <Download className="h-3.5 w-3.5" />
                      </a>
                      <button
                        onClick={() =>
                          setGallery((prev) => prev.filter((item) => item.id !== frame.id))
                        }
                        className="rounded border border-slate-800 bg-[#0d111a] p-1 text-slate-400 hover:text-rose-300"
                        title="Remove frame"
                      >
                        <Trash2 className="h-3.5 w-3.5" />
                      </button>
                    </div>
                  </div>
                </div>
              );
            })}
          </div>
        )}
      </div>

      {/* Discovered Constructions Archive */}
      <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
        <div className="mb-3 flex items-center justify-between">
          <div>
            <h3 className="text-sm font-semibold text-slate-100">
              Discovered Constructions Archive ({state.discoveries.length})
            </h3>
            <p className="text-xs text-slate-400">
              Novel fixed-point algebras, live CA laws, torus GCD witnesses, and Horn closures discovered during exploration. Click any card to re-inject it.
            </p>
          </div>
        </div>

        {state.discoveries.length === 0 ? (
          <div className="rounded-xl border border-dashed border-slate-800 bg-[#07090e] p-6 text-center font-mono text-xs text-slate-500">
            Waiting for novel fixed points, oscillating CA laws, or Horn closures...
          </div>
        ) : (
          <div className="grid grid-cols-1 gap-2.5 sm:grid-cols-2 lg:grid-cols-3">
            {state.discoveries.map((disc) => {
              const meta = KIND_META[disc.kind];
              return (
                <button
                  key={disc.id}
                  onClick={() => applyDiscovery(disc)}
                  className="rounded-xl border border-slate-800 bg-[#07090e] p-3 text-left transition hover:border-amber-500/50 hover:bg-slate-900/60"
                >
                  <div className="flex items-center justify-between gap-2">
                    <span className={`rounded border px-1.5 py-0.5 font-mono text-[10px] ${meta.badge}`}>
                      {meta.label}
                    </span>
                    <span className="font-mono text-[10px] text-slate-500">tick #{disc.tick}</span>
                  </div>
                  <div className="mt-1.5 text-xs font-semibold text-slate-100">{disc.title}</div>
                  <div className="mt-1 font-mono text-[10px] text-slate-400">{disc.detail}</div>
                </button>
              );
            })}
          </div>
        )}
      </div>

      {/* Frame Lightbox Modal */}
      {previewFrame && (
        <div className="fixed inset-0 z-50 flex items-center justify-center bg-black/80 p-4">
          <div className="w-full max-w-4xl overflow-hidden rounded-2xl border border-slate-700 bg-[#0d111a] shadow-2xl">
            <div className="flex items-center justify-between border-b border-slate-800 px-4 py-3">
              <div>
                <div className="text-sm font-semibold text-slate-100">{previewFrame.title}</div>
                <div className="font-mono text-[11px] text-slate-400">
                  {previewFrame.expression}
                </div>
              </div>
              <button
                onClick={() => setPreviewFrame(null)}
                className="rounded-lg p-1.5 text-slate-400 hover:bg-slate-800 hover:text-slate-100"
              >
                <X className="h-4 w-4" />
              </button>
            </div>
            <div className="bg-black p-2">
              <img
                src={previewFrame.dataUrl}
                alt={previewFrame.title}
                className="max-h-[65vh] w-full rounded-lg object-contain"
              />
            </div>
            <div className="flex flex-wrap items-center justify-between gap-2 border-t border-slate-800 px-4 py-3 text-xs">
              <span className="font-mono text-slate-400">
                tick #{previewFrame.tick} · topology: {previewFrame.topology} · captured at{' '}
                {previewFrame.capturedAt}
              </span>
              <div className="flex items-center gap-2">
                <a
                  href={previewFrame.dataUrl}
                  download={`organism-tick-${previewFrame.tick}.png`}
                  className="inline-flex items-center gap-1.5 rounded-lg border border-slate-700 bg-slate-800 px-3 py-1.5 font-mono text-slate-200 hover:bg-slate-700"
                >
                  <Download className="h-3.5 w-3.5" />
                  Download PNG
                </a>
                <button
                  onClick={() => restoreCapturedFrame(previewFrame)}
                  className="inline-flex items-center gap-1.5 rounded-lg border border-cyan-500/40 bg-cyan-500/20 px-3 py-1.5 font-mono text-cyan-200 hover:bg-cyan-500/30"
                >
                  Restore This Snapshot
                </button>
              </div>
            </div>
          </div>
        </div>
      )}
    </div>
  );
};
