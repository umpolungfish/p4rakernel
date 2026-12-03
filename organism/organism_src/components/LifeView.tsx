import React, { useCallback, useEffect, useMemo, useRef, useState } from 'react';
import {
  Camera,
  CheckCircle2,
  Download,
  Grid,
  Pause,
  Play,
  RotateCcw,
  ShieldCheck,
  SkipForward,
  Trash2,
  XCircle,
} from 'lucide-react';
import { OrganismReturn, colonyPositions } from '../lib/organismReceipt';
import {
  LifeBoundary,
  LifeRule,
  LifeSeed,
  SelfTestResult,
  gridsEqual,
  parseHexPattern,
  populations,
  runLifeSelftest,
  seedLifeGrid,
  stepConway,
  stepMonotone,
} from '../lib/lifeEngine';
import { ATOMS, maskToSetString } from '../lib/sixteen3';
import {
  Organism3DCanvas,
  Organism3DHandle,
  Topology3DMode,
} from './Organism3DCanvas';

interface LifeViewProps {
  receipt: OrganismReturn;
}

const DEFAULT_W = 48;
const DEFAULT_H = 30;
const BLINKER_HEX = '000\n222\n000';
const COMPOSITE_GLIDER_HEX =
  '0000000000\n0060000000\n000b000000\n0666000000\n0000000000\n0000000000\n0000000000\n0000000000';

export const LifeView: React.FC<LifeViewProps> = ({ receipt }) => {
  const threeRef = useRef<Organism3DHandle | null>(null);

  const [rule, setRule] = useState<LifeRule>('monotone');
  const [seed, setSeed] = useState<LifeSeed>('bcluster');
  const [boundary, setBoundary] = useState<LifeBoundary>('toroidal');
  const [topology, setTopology] = useState<Topology3DMode>('strata');
  const [showEmptySea, setShowEmptySea] = useState(true);
  const [playing, setPlaying] = useState(true);
  const [fps, setFps] = useState(8);
  const [brushMask, setBrushMask] = useState(8);
  const [patternText, setPatternText] = useState(BLINKER_HEX);
  const [customGridSize, setCustomGridSize] = useState<{ w: number; h: number }>({
    w: DEFAULT_W,
    h: DEFAULT_H,
  });
  const [selftest, setSelftest] = useState<SelfTestResult[]>(() => runLifeSelftest());
  const [capturedSnaps, setCapturedSnaps] = useState<{ id: string; gen: number; url: string }[]>([]);

  const gridRef = useRef<Uint8Array>(seedLifeGrid('bcluster', DEFAULT_W, DEFAULT_H));
  const dimsRef = useRef<{ w: number; h: number }>({ w: DEFAULT_W, h: DEFAULT_H });

  const [gen, setGen] = useState(0);
  const [version, setVersion] = useState(0);
  const [lfpReached, setLfpReached] = useState(false);
  const [lastEvents, setLastEvents] = useState<{
    births: [number, number, number, number];
    deaths: [number, number, number, number];
  }>({ births: [0, 0, 0, 0], deaths: [0, 0, 0, 0] });
  const [history, setHistory] = useState<[number, number, number, number][]>(() => [
    populations(gridRef.current),
  ]);

  const colonyCoords = useMemo(() => {
    const pos = colonyPositions(receipt.nodes, DEFAULT_W, DEFAULT_H);
    const out: { x: number; y: number; mask: number }[] = [];
    for (const n of receipt.nodes) {
      const pt = pos.get(n.id);
      if (pt) {
        out.push({ x: pt[0], y: pt[1], mask: n.state || n.boundary || 8 });
      }
    }
    return out;
  }, [receipt.nodes]);

  const applySeed = useCallback(
    (nextSeed: LifeSeed, w = DEFAULT_W, h = DEFAULT_H) => {
      const g = seedLifeGrid(nextSeed, w, h, colonyCoords);
      dimsRef.current = { w, h };
      setCustomGridSize({ w, h });
      gridRef.current = g;
      setGen(0);
      setVersion((v) => v + 1);
      setLfpReached(false);
      setLastEvents({ births: [0, 0, 0, 0], deaths: [0, 0, 0, 0] });
      setHistory([populations(g)]);
    },
    [colonyCoords],
  );

  const loadHexPattern = useCallback((raw: string, nextRule: LifeRule, nextBoundary: LifeBoundary) => {
    const parsed = parseHexPattern(raw);
    if (!parsed) return;
    dimsRef.current = { w: parsed.width, h: parsed.height };
    setCustomGridSize({ w: parsed.width, h: parsed.height });
    gridRef.current = parsed.cells;
    setRule(nextRule);
    setBoundary(nextBoundary);
    setGen(0);
    setVersion((v) => v + 1);
    setLfpReached(false);
    setHistory([populations(parsed.cells)]);
    setPlaying(true);
  }, []);

  const stepOnce = useCallback(() => {
    const { w, h } = dimsRef.current;
    const prev = gridRef.current;

    if (rule === 'monotone') {
      const nxt = stepMonotone(prev, w, h, boundary);
      if (gridsEqual(prev, nxt)) {
        setLfpReached(true);
        setPlaying(false);
        return;
      }
      gridRef.current = nxt;
      setGen((g) => g + 1);
      setVersion((v) => v + 1);
      setHistory((prevHist) => [...prevHist.slice(-119), populations(nxt)]);
    } else {
      const { next, births, deaths } = stepConway(prev, w, h, boundary);
      gridRef.current = next;
      setGen((g) => g + 1);
      setVersion((v) => v + 1);
      setLastEvents({ births, deaths });
      setHistory((prevHist) => [...prevHist.slice(-119), populations(next)]);
    }
  }, [boundary, rule]);

  useEffect(() => {
    if (!playing) return;
    const ms = Math.max(35, Math.round(1000 / fps));
    const t = window.setInterval(stepOnce, ms);
    return () => window.clearInterval(t);
  }, [playing, fps, stepOnce]);

  const handleCellPaint3D = useCallback(
    (gx: number, gy: number) => {
      const { w } = dimsRef.current;
      gridRef.current[gy * w + gx] = brushMask;
      setLfpReached(false);
      setVersion((v) => v + 1);
      setHistory((prev) => [...prev.slice(-119), populations(gridRef.current)]);
    },
    [brushMask],
  );

  const saveSnap = (explicitUrl?: string) => {
    const url = explicitUrl ?? threeRef.current?.captureFrame();
    if (!url) return;
    setCapturedSnaps((prev) => [{ id: `life-${Date.now()}`, gen, url }, ...prev].slice(0, 8));
  };

  const currentPops = history[history.length - 1] ?? [0, 0, 0, 0];
  const totalCells = customGridSize.w * customGridSize.h;

  return (
    <div className="space-y-4">
      {/* Control Header */}
      <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
        <div className="flex flex-wrap items-center justify-between gap-3">
          <div>
            <div className="flex items-center gap-2">
              <Grid className="h-4 w-4 text-emerald-400" />
              <h2 className="text-base font-semibold text-slate-100">
                SIXTEEN₃ Cellular Automaton 3D{' '}
                <span className="font-mono text-xs text-emerald-400">pixels life &amp; nlife</span>
              </h2>
            </div>
            <p className="mt-0.5 text-xs text-slate-400">
              View <code className="text-slate-300">P({'{N,T,F,B}'})</code> stratified across four 3D crystal rails, wrapped on a Torus T², or extruded as a 3D heightfield.
            </p>
          </div>

          <div className="flex flex-wrap items-center gap-2">
            <button
              onClick={() => setPlaying((p) => !p)}
              className="inline-flex items-center gap-1.5 rounded-lg border border-emerald-500/40 bg-emerald-500/15 px-3 py-1.5 text-xs font-medium text-emerald-200 transition hover:bg-emerald-500/25"
            >
              {playing ? <Pause className="h-3.5 w-3.5" /> : <Play className="h-3.5 w-3.5" />}
              {playing ? 'Pause' : 'Play'}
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
              onClick={() => applySeed(seed)}
              className="inline-flex items-center gap-1.5 rounded-lg border border-slate-700 bg-slate-800/70 px-2.5 py-1.5 text-xs font-medium text-slate-200 transition hover:bg-slate-700"
            >
              <RotateCcw className="h-3.5 w-3.5" />
              Reset
            </button>
            <button
              onClick={() => saveSnap()}
              className="inline-flex items-center gap-1.5 rounded-lg border border-amber-500/40 bg-amber-500/15 px-2.5 py-1.5 text-xs font-medium text-amber-200 transition hover:bg-amber-500/25"
            >
              <Camera className="h-3.5 w-3.5" />
              Capture
            </button>
          </div>
        </div>

        <div className="mt-3 flex flex-wrap items-center justify-between gap-3 border-t border-slate-800/70 pt-3 text-xs">
          <div className="flex flex-wrap items-center gap-2">
            <label className="flex items-center gap-1.5 text-slate-400">
              <span>Rule</span>
              <select
                value={rule}
                onChange={(e) => {
                  setRule(e.target.value as LifeRule);
                  setLfpReached(false);
                }}
                className="rounded border border-slate-700 bg-[#07090e] px-2 py-1 font-mono text-slate-100"
              >
                <option value="monotone">monotone (Tarski LFP)</option>
                <option value="conway">conway (B3/S23 per rail)</option>
              </select>
            </label>

            <label className="flex items-center gap-1.5 text-slate-400">
              <span>Seed</span>
              <select
                value={seed}
                onChange={(e) => {
                  const s = e.target.value as LifeSeed;
                  setSeed(s);
                  if (s === 'glider') setRule('conway');
                  applySeed(s);
                }}
                className="rounded border border-slate-700 bg-[#07090e] px-2 py-1 font-mono text-slate-100"
              >
                <option value="bcluster">bcluster (avalanche)</option>
                <option value="phases">phases (T/F pinning)</option>
                <option value="upgrade">upgrade (T over B-sea)</option>
                <option value="glider">glider (Conway lift)</option>
                <option value="organism">organism (colony receipt)</option>
                <option value="random">random</option>
              </select>
            </label>

            <label className="flex items-center gap-1.5 text-slate-400">
              <span>Boundary</span>
              <select
                value={boundary}
                onChange={(e) => setBoundary(e.target.value as LifeBoundary)}
                className="rounded border border-slate-700 bg-[#07090e] px-2 py-1 font-mono text-slate-100"
              >
                <option value="toroidal">toroidal</option>
                <option value="dead">dead</option>
              </select>
            </label>
          </div>

          <div className="flex flex-wrap items-center gap-3">
            <label className="flex cursor-pointer items-center gap-1.5 text-slate-300">
              <input
                type="checkbox"
                checked={showEmptySea}
                onChange={(e) => setShowEmptySea(e.target.checked)}
                className="accent-emerald-400"
              />
              <span>Show Empty Sockets</span>
            </label>

            <div className="flex items-center gap-1.5">
              <span className="text-slate-400">FPS</span>
              <input
                type="range"
                min={1}
                max={24}
                value={fps}
                onChange={(e) => setFps(Number(e.target.value))}
                className="w-16 accent-emerald-400"
              />
              <span className="w-4 font-mono text-emerald-300">{fps}</span>
            </div>
          </div>
        </div>
      </div>

      {/* Main 3D Viewport + Population Curves / Hex Loader */}
      <div className="grid grid-cols-1 gap-4 lg:grid-cols-12">
        <div className="space-y-3 lg:col-span-8">
          <div className="rounded-xl border border-slate-800/80 bg-[#07090e] p-3">
            <Organism3DCanvas
              ref={threeRef}
              W={customGridSize.w}
              H={customGridSize.h}
              grid={gridRef.current}
              dataVersion={version}
              topology={topology}
              onTopologyChange={setTopology}
              onCellClick={handleCellPaint3D}
              onCaptureFrame={(url) => saveSnap(url)}
              showEmptySea={showEmptySea}
              heightClass="h-[460px]"
              accentLabel={`SIXTEEN₃ LIFE 3D · ${customGridSize.w}×${customGridSize.h} (${boundary})`}
            />

            {/* Status Line + Brush Picker */}
            <div className="mt-2.5 flex flex-wrap items-center justify-between gap-2 rounded-lg border border-slate-800/80 bg-[#0d111a] px-3 py-2 font-mono text-[11px]">
              <div className="flex flex-wrap items-center gap-x-4 gap-y-1 text-slate-300">
                <span>
                  <span className="text-slate-500">grid </span>
                  {customGridSize.w}×{customGridSize.h}
                </span>
                <span>
                  <span className="text-slate-500">gen </span>
                  <span className="text-emerald-300">{gen}</span>
                </span>
                <span>
                  <span className="text-slate-500">pops </span>
                  <span className="text-blue-400">N:{currentPops[0]} </span>
                  <span className="text-emerald-400">T:{currentPops[1]} </span>
                  <span className="text-rose-400">F:{currentPops[2]} </span>
                  <span className="text-amber-400">B:{currentPops[3]}</span>
                </span>
              </div>
              {lfpReached ? (
                <span className="rounded bg-amber-500/20 px-2 py-0.5 text-[10px] font-semibold text-amber-300">
                  LFP REACHED (least fixed point above C₀)
                </span>
              ) : rule === 'conway' ? (
                <span className="text-[10px] text-slate-400">
                  +{lastEvents.births.reduce((a, b) => a + b, 0)} births · -
                  {lastEvents.deaths.reduce((a, b) => a + b, 0)} deaths
                </span>
              ) : null}
            </div>

            {/* Interactive 16-state mask brush */}
            <div className="mt-2 flex flex-wrap items-center gap-1.5 text-[11px]">
              <span className="mr-1 font-mono text-slate-400">3D Paint mask:</span>
              {[0, 1, 2, 4, 8, 3, 5, 6, 10, 11, 15].map((m) => (
                <button
                  key={m}
                  onClick={() => setBrushMask(m)}
                  className={`rounded border px-1.5 py-0.5 font-mono transition ${
                    brushMask === m
                      ? 'border-amber-400 bg-amber-500/20 text-amber-200'
                      : 'border-slate-800 bg-[#0d111a] text-slate-400 hover:text-slate-200'
                  }`}
                >
                  {m.toString(16)} {maskToSetString(m)}
                </button>
              ))}
            </div>

            {capturedSnaps.length > 0 && (
              <div className="mt-2.5 flex items-center gap-2 overflow-x-auto rounded-lg border border-slate-800 bg-[#0d111a] p-2">
                {capturedSnaps.map((snap) => (
                  <div key={snap.id} className="relative shrink-0 overflow-hidden rounded border border-slate-700">
                    <img src={snap.url} alt={`gen ${snap.gen}`} className="h-14 w-24 object-cover" />
                    <div className="absolute inset-x-0 bottom-0 flex items-center justify-between bg-black/75 px-1 py-0.5 font-mono text-[9px] text-slate-200">
                      <span>g{snap.gen}</span>
                      <div className="flex items-center gap-1">
                        <a href={snap.url} download={`life-gen-${snap.gen}.png`} className="hover:text-emerald-300">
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

          {/* Monotonicity / Population Trajectory SVG */}
          <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-3">
            <div className="mb-2 flex items-center justify-between text-xs">
              <span className="font-medium text-slate-200">
                Information-Order Population Trajectory
              </span>
              <span className="font-mono text-[11px] text-slate-400">
                {rule === 'monotone'
                  ? 'monotone chain: populations never decrease'
                  : 'Conway B3/S23 independent rail counts'}
              </span>
            </div>
            <svg viewBox="0 0 600 110" className="h-28 w-full rounded bg-[#07090e]">
              {ATOMS.map((atom, bIdx) => {
                if (history.length < 2) return null;
                const pts = history
                  .map((row, idx) => {
                    const x = (idx / Math.max(1, history.length - 1)) * 580 + 10;
                    const y = 100 - (row[bIdx] / Math.max(1, totalCells)) * 88;
                    return `${x.toFixed(1)},${y.toFixed(1)}`;
                  })
                  .join(' ');
                return (
                  <polyline
                    key={atom.label}
                    fill="none"
                    stroke={atom.hex}
                    strokeWidth="2"
                    points={pts}
                  />
                );
              })}
            </svg>
          </div>
        </div>

        {/* Right Panel: Hex Pattern Runner (nlife / blinker.txt) + selftest */}
        <div className="space-y-3 lg:col-span-4">
          <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
            <div className="mb-2 flex items-center justify-between">
              <h3 className="text-xs font-semibold text-slate-200">
                Native Hex Pattern (<code className="text-amber-300">nlife</code>)
              </h3>
              <span className="font-mono text-[10px] text-slate-500">0..f · .=0 · #=2</span>
            </div>

            <div className="mb-2 flex flex-wrap gap-1.5 text-[11px]">
              <button
                onClick={() => {
                  setPatternText(BLINKER_HEX);
                  loadHexPattern(BLINKER_HEX, 'conway', 'toroidal');
                }}
                className="rounded border border-slate-700 bg-slate-800/70 px-2 py-1 font-mono text-slate-200 hover:bg-slate-700"
              >
                organism/blinker.txt (3×3)
              </button>
              <button
                onClick={() => {
                  setPatternText(COMPOSITE_GLIDER_HEX);
                  loadHexPattern(COMPOSITE_GLIDER_HEX, 'conway', 'toroidal');
                }}
                className="rounded border border-slate-700 bg-slate-800/70 px-2 py-1 font-mono text-slate-200 hover:bg-slate-700"
              >
                {'{T,F}'}/{'{N,T,B}'} Glider
              </button>
            </div>

            <textarea
              value={patternText}
              onChange={(e) => setPatternText(e.target.value)}
              rows={5}
              spellCheck={false}
              className="w-full rounded-lg border border-slate-800 bg-[#07090e] p-2 font-mono text-xs text-slate-200 focus:border-emerald-500/50 focus:outline-none"
            />
            <button
              onClick={() => loadHexPattern(patternText, rule, boundary)}
              className="mt-2 w-full rounded-lg border border-emerald-500/40 bg-emerald-500/15 py-1.5 text-xs font-medium text-emerald-200 transition hover:bg-emerald-500/25"
            >
              Load Hex Grid into 3D Automaton
            </button>
          </div>

          {/* pixels.py --selftest */}
          <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
            <div className="mb-3 flex items-center justify-between">
              <div className="flex items-center gap-1.5 text-xs font-semibold text-slate-200">
                <ShieldCheck className="h-4 w-4 text-emerald-400" />
                Kernel CA Verification (<code className="text-slate-400">--selftest</code>)
              </div>
              <button
                onClick={() => setSelftest(runLifeSelftest())}
                className="rounded border border-slate-700 bg-slate-800/70 px-2 py-0.5 font-mono text-[10px] text-slate-300 hover:bg-slate-700"
              >
                Re-run
              </button>
            </div>

            <div className="space-y-2">
              {selftest.map((res, idx) => (
                <div
                  key={idx}
                  className="rounded-lg border border-slate-800 bg-[#07090e] p-2.5 text-xs"
                >
                  <div className="flex items-center justify-between gap-2">
                    <span className="font-medium text-slate-200">{res.name}</span>
                    {res.passed ? (
                      <CheckCircle2 className="h-4 w-4 shrink-0 text-emerald-400" />
                    ) : (
                      <XCircle className="h-4 w-4 shrink-0 text-rose-400" />
                    )}
                  </div>
                  <div className="mt-0.5 font-mono text-[10px] text-slate-400">{res.detail}</div>
                </div>
              ))}
            </div>
          </div>
        </div>
      </div>
    </div>
  );
};
