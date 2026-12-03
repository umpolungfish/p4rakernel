import React, { useCallback, useEffect, useMemo, useRef, useState } from 'react';
import {
  Activity,
  Compass,
  Cpu,
  Pause,
  Play,
  RotateCcw,
  SkipForward,
  Sparkles,
} from 'lucide-react';
import { OrganismReturn } from '../lib/organismReceipt';
import {
  FEED_ROWS,
  FactorFeedState,
  Y_CONTROLLER_GLOSS,
  Y_CONTROLLER_WORD,
  computeOddCosetWheel,
  createFactorFeedState,
  describeFactorFeedCell,
  probeCellInFactorFeed,
  stepFactorFeed,
} from '../lib/torusHornEngine';
import { Organism3DCanvas, Organism3DHandle, Topology3DMode } from './Organism3DCanvas';

interface TorusFeedViewProps {
  receipt: OrganismReturn;
}

const PRESETS: { label: string; value: string }[] = [
  { label: 'Semiprime (3233)', value: '3233' },
  { label: 'Semiprime (10403)', value: '10403' },
  { label: '41-bit (1099511627779)', value: '1099511627779' },
  { label: '32-bit Prime (4294967291)', value: '4294967291' },
  { label: '128-bit', value: '229246942561596014115497202574310411479' },
];

const HORN_ROWS_BY_LANE = [
  FEED_ROWS.HORN_U,
  FEED_ROWS.HORN_V,
  FEED_ROWS.HORN_P,
  FEED_ROWS.HORN_Q,
] as const;

const Y_GLYPHS = Array.from(Y_CONTROLLER_WORD);

const PHASE_BADGE: Record<FactorFeedState['phase'], { label: string; cls: string }> = {
  receipt: {
    label: 'RECEIPT REPLAY',
    cls: 'border-cyan-500/40 bg-cyan-500/15 text-cyan-200',
  },
  lift: {
    label: '2-ADIC LIFT',
    cls: 'border-sky-500/40 bg-sky-500/15 text-sky-200',
  },
  horn: {
    label: 'HORN × NESTED SQ',
    cls: 'border-amber-500/40 bg-amber-500/15 text-amber-200',
  },
  'y-torus': {
    label: 'Y-REENTRY × PRIME-TORUS',
    cls: 'border-violet-500/40 bg-violet-500/15 text-violet-200',
  },
  factored: {
    label: '⊡ Y-FIXED CLOSURE',
    cls: 'border-emerald-500/50 bg-emerald-500/20 text-emerald-200',
  },
  prime: {
    label: 'PRIME CERTIFIED',
    cls: 'border-teal-500/40 bg-teal-500/15 text-teal-200',
  },
};

function fmtBig(v: bigint, maxChars = 24): string {
  const s = v.toString();
  if (s.length <= maxChars) return s;
  return `${s.slice(0, 12)}…${s.slice(-9)} (${s.length}d)`;
}

export const TorusFeedView: React.FC<TorusFeedViewProps> = ({ receipt }) => {
  const initialN = useMemo(() => {
    if (receipt.task?.source_word && /^[TF]+$/.test(receipt.task.source_word)) {
      const bin = receipt.task.source_word
        .split('')
        .map((c) => (c === 'T' ? '1' : '0'))
        .join('');
      try {
        const val = BigInt(`0b${bin}`);
        if (val >= 15n) return val % 2n === 0n ? val + 1n : val;
      } catch {
        // Fallback below
      }
    }
    return 10403n;
  }, [receipt.task?.source_word]);

  const [nText, setNText] = useState(initialN.toString());
  const [activeN, setActiveN] = useState<bigint>(initialN);
  const [activeCoset, setActiveCoset] = useState<number>(3);
  const [inputErr, setInputErr] = useState<string | null>(null);

  const [feedState, setFeedState] = useState<FactorFeedState>(() =>
    createFactorFeedState(initialN, receipt.task, 3),
  );
  const [playing, setPlaying] = useState(true);
  const [stepsPerSec, setStepsPerSec] = useState(4);
  const [topology, setTopology] = useState<Topology3DMode>('torus');
  const [capturedFrames, setCapturedFrames] = useState<string[]>([]);
  const canvas3DRef = useRef<Organism3DHandle | null>(null);

  const resetSolver = useCallback(
    (nVal: bigint, cosetVal: number) => {
      setFeedState(createFactorFeedState(nVal, receipt.task, cosetVal));
      setPlaying(true);
    },
    [receipt.task],
  );

  // Sync if user loads a different receipt with a factoring task
  useEffect(() => {
    setActiveN(initialN);
    setNText(initialN.toString());
    setFeedState(createFactorFeedState(initialN, receipt.task, activeCoset));
  }, [initialN, receipt.task]); // eslint-disable-line react-hooks/exhaustive-deps

  const handleAnalyze = (raw: string) => {
    const cleaned = raw.trim();
    if (!/^\d+$/.test(cleaned)) {
      setInputErr('Enter a positive odd decimal integer.');
      return;
    }
    let val = BigInt(cleaned);
    if (val < 15n) val = 15n;
    if (val % 2n === 0n) val += 1n;
    setInputErr(null);
    setActiveN(val);
    setNText(val.toString());
    resetSolver(val, activeCoset);
  };

  const handleCosetSelect = (coset: number) => {
    setActiveCoset(coset);
    resetSolver(activeN, coset);
  };

  const wheel = useMemo(() => computeOddCosetWheel(activeN), [activeN]);

  // Live incremental factorization timer
  useEffect(() => {
    if (!playing) return;
    if (feedState.phase === 'factored' || feedState.phase === 'prime') return;
    const intervalMs = Math.max(60, Math.round(1000 / Math.max(1, stepsPerSec)));
    const id = window.setInterval(() => {
      setFeedState((prev) => stepFactorFeed(prev));
    }, intervalMs);
    return () => window.clearInterval(id);
  }, [playing, stepsPerSec, feedState.phase]);

  const handleCellClick = useCallback((x: number, y: number) => {
    setFeedState((prev) => probeCellInFactorFeed(prev, x, y));
  }, []);

  const describeCell = useCallback(
    (x: number, y: number) => describeFactorFeedCell(feedState, x, y),
    [feedState],
  );

  const phaseMeta = PHASE_BADGE[feedState.phase];
  const forcedSet = useMemo(
    () => new Set(feedState.lastForcedBits.map((f) => `${f.lane}:${f.bit}`)),
    [feedState.lastForcedBits],
  );

  return (
    <div className="space-y-4">
      {/* Input N Bar, Presets & Status Header */}
      <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
        <div className="flex flex-wrap items-center justify-between gap-3">
          <div>
            <h2 className="text-base font-semibold text-slate-100">
              Live Toroidal Factorization Feed{' '}
              <span className="font-mono text-xs text-amber-400">64×32 manifold</span>
            </h2>
            <p className="mt-0.5 font-mono text-xs text-slate-400">
              Every orb, glow tether, and beam maps 1-to-1 to the native Y-combinator reentry controller (<code className="text-violet-300">⊡</code>), 2-adic lift, Horn contraction, Prime-Torus SIC rotor, and Stark unit norm.
            </p>
          </div>
          <div className="flex flex-wrap gap-1.5">
            {PRESETS.map((pr) => (
              <button
                key={pr.label}
                onClick={() => handleAnalyze(pr.value)}
                className={`rounded-lg border px-2.5 py-1 font-mono text-xs transition ${
                  activeN.toString() === pr.value
                    ? 'border-amber-500/50 bg-amber-500/15 text-amber-200'
                    : 'border-slate-800 bg-[#07090e] text-slate-300 hover:border-slate-700'
                }`}
              >
                {pr.label}
              </button>
            ))}
          </div>
        </div>

        <form
          onSubmit={(e) => {
            e.preventDefault();
            handleAnalyze(nText);
          }}
          className="mt-3 flex flex-wrap items-center gap-2"
        >
          <input
            type="text"
            value={nText}
            onChange={(e) => setNText(e.target.value)}
            placeholder="Enter odd integer N..."
            className="min-w-[260px] flex-1 rounded-lg border border-slate-800 bg-[#07090e] px-3 py-2 font-mono text-xs text-slate-100 focus:border-amber-500/50 focus:outline-none"
          />
          <button
            type="submit"
            className="inline-flex items-center gap-1.5 rounded-lg border border-amber-500/50 bg-amber-500/20 px-4 py-2 text-xs font-semibold text-amber-200 transition hover:bg-amber-500/30"
          >
            Factor N
          </button>
        </form>
        {inputErr && <p className="mt-1.5 font-mono text-xs text-rose-400">{inputErr}</p>}

        {/* Live 3D Manifold Viewport + Register Map & Telemetry */}
        <div className="mt-4 grid grid-cols-1 gap-4 xl:grid-cols-12">
          <div className="space-y-2.5 xl:col-span-8">
            <div className="flex flex-wrap items-center justify-between gap-2 rounded-lg border border-slate-800 bg-[#07090e] px-3 py-2">
              <div className="flex flex-wrap items-center gap-2 font-mono text-xs">
                <span className={`rounded border px-2 py-0.5 text-[10px] font-semibold ${phaseMeta.cls}`}>
                  {phaseMeta.label}
                </span>
                <span className="text-slate-300">tick {feedState.tick}</span>
                <span className="text-slate-600">·</span>
                <span className="text-cyan-300">{feedState.statusText}</span>
              </div>

              <div className="flex flex-wrap items-center gap-1.5 font-mono text-xs">
                <button
                  onClick={() => setPlaying((p) => !p)}
                  disabled={feedState.phase === 'factored' || feedState.phase === 'prime'}
                  className="inline-flex items-center gap-1 rounded-md border border-slate-700 bg-slate-800/80 px-2.5 py-1 text-slate-200 transition hover:bg-slate-700 disabled:opacity-40"
                >
                  {playing ? <Pause className="h-3 w-3" /> : <Play className="h-3 w-3" />}
                  {playing ? 'Pause' : 'Play'}
                </button>
                <button
                  onClick={() => {
                    setPlaying(false);
                    setFeedState((prev) => stepFactorFeed(prev));
                  }}
                  disabled={feedState.phase === 'factored' || feedState.phase === 'prime'}
                  className="inline-flex items-center gap-1 rounded-md border border-slate-700 bg-slate-800/80 px-2.5 py-1 text-slate-200 transition hover:bg-slate-700 disabled:opacity-40"
                  title="Advance exactly 1 algebraic operation"
                >
                  <SkipForward className="h-3 w-3" />
                  Step
                </button>
                <button
                  onClick={() => resetSolver(activeN, activeCoset)}
                  className="inline-flex items-center gap-1 rounded-md border border-slate-700 bg-slate-800/80 px-2 py-1 text-slate-200 transition hover:bg-slate-700"
                  title="Restart factorization from bit 0"
                >
                  <RotateCcw className="h-3 w-3" />
                </button>
                <div className="ml-1 flex items-center gap-1.5 rounded-md border border-slate-800 px-2 py-1 text-[10px] text-slate-400">
                  <span>{stepsPerSec} op/s</span>
                  <input
                    type="range"
                    min={1}
                    max={16}
                    value={stepsPerSec}
                    onChange={(e) => setStepsPerSec(Number(e.target.value))}
                    className="w-16 accent-amber-400"
                  />
                </div>
              </div>
            </div>

            <Organism3DCanvas
              ref={canvas3DRef}
              W={feedState.W}
              H={feedState.H}
              grid={feedState.grid}
              body={feedState.body}
              nodes={feedState.nodes}
              activeTipPos={feedState.activeTipPos}
              beams={feedState.beams}
              ripples={feedState.ripples}
              dataVersion={feedState.tick}
              topology={topology}
              onTopologyChange={setTopology}
              onCellClick={handleCellClick}
              onCaptureFrame={(url) => setCapturedFrames((prev) => [url, ...prev].slice(0, 6))}
              describeCell={describeCell}
              clickHint="Drag: Orbit · Scroll: Zoom · Click Y-glyph/Horn/rotor orb: Trigger reentry or probe bit"
              accentLabel={`N = ${fmtBig(feedState.n, 22)} (${feedState.width}b)`}
              heightClass="h-[500px]"
            />

            {capturedFrames.length > 0 && (
              <div className="flex flex-wrap items-center gap-2 rounded-lg border border-slate-800 bg-[#07090e] p-2">
                <span className="font-mono text-[10px] text-slate-500">CAPTURES</span>
                {capturedFrames.map((src, i) => (
                  <img
                    key={i}
                    src={src}
                    alt={`Factor manifold frame ${i + 1}`}
                    className="h-12 w-20 rounded border border-slate-700 object-cover"
                  />
                ))}
              </div>
            )}
          </div>

          {/* Right Column: Live Register Readout + Row Map + Operation Log */}
          <div className="space-y-3 xl:col-span-4">
            {/* Live Witness Metrics */}
            <div className="rounded-xl border border-slate-800 bg-[#07090e] p-3 font-mono text-xs">
              <div className="mb-2 flex items-center justify-between">
                <span className="flex items-center gap-1.5 text-[11px] font-semibold text-slate-200">
                  <Activity className="h-3.5 w-3.5 text-amber-400" />
                  Active Factorization Registers
                </span>
                <span className="text-[10px] text-slate-500">coset p≡{feedState.activeCoset} (mod 8)</span>
              </div>

              <div className="grid grid-cols-2 gap-2">
                <div className="rounded-lg border border-slate-800/80 bg-[#0b101b] p-2">
                  <div className="text-[10px] text-slate-500">
                    {feedState.foundP ? 'FACTOR p' : 'ROTOR x / candP'}
                  </div>
                  <div className="mt-0.5 truncate text-cyan-300" title={feedState.candP.toString()}>
                    {fmtBig(feedState.candP, 18)}
                  </div>
                </div>
                <div className="rounded-lg border border-slate-800/80 bg-[#0b101b] p-2">
                  <div className="text-[10px] text-slate-500">
                    {feedState.foundQ ? 'FACTOR q' : 'ROTOR y / candQ'}
                  </div>
                  <div className="mt-0.5 truncate text-slate-200" title={feedState.candQ.toString()}>
                    {fmtBig(feedState.candQ, 18)}
                  </div>
                </div>
                <div className="rounded-lg border border-slate-800/80 bg-[#0b101b] p-2">
                  <div className="text-[10px] text-slate-500">SIC CHORD / REM</div>
                  <div
                    className={`mt-0.5 truncate ${
                      feedState.remainder === 0n ? 'font-semibold text-emerald-400' : 'text-rose-300'
                    }`}
                    title={feedState.remainder.toString()}
                  >
                    {fmtBig(feedState.remainder, 18)}
                  </div>
                </div>
                <div className="rounded-lg border border-slate-800/80 bg-[#0b101b] p-2">
                  <div className="text-[10px] text-slate-500">GCD(witness, N)</div>
                  <div
                    className={`mt-0.5 truncate font-semibold ${
                      feedState.gcdWitness > 1n && feedState.gcdWitness < feedState.n
                        ? 'text-emerald-400'
                        : 'text-amber-300'
                    }`}
                  >
                    {fmtBig(feedState.gcdWitness, 18)}
                  </div>
                </div>
              </div>

              {/* Native Y-Combinator Controller Word ('⊥∋∋⊣⊣⊙∈∈≻⊙⊞≺⊤⊡') & SIXTEEN_3 Reentry Strip */}
              <div className="mt-2.5 rounded-lg border border-slate-800/80 bg-[#0b101b] p-2">
                <div className="flex items-center justify-between text-[10px] text-slate-400">
                  <span>Y-CONTROLLER (y=16)</span>
                  <span className="text-violet-300">
                    p={feedState.torusPendingPrime}/{feedState.torusBound} · stg {feedState.torusStage}
                  </span>
                </div>
                <div className="mt-1.5 flex flex-wrap gap-1">
                  {Y_GLYPHS.map((g, idx) => {
                    const active = idx === feedState.yCursor;
                    const done = idx < feedState.yCursor;
                    return (
                      <button
                        key={idx}
                        type="button"
                        onClick={() => handleCellClick(idx, FEED_ROWS.Y_CONTROLLER)}
                        title={`#${idx} ${g} — ${Y_CONTROLLER_GLOSS[idx]?.name ?? ''} (click to step SIXTEEN₃ reentry)`}
                        className={`flex h-5 w-5 items-center justify-center rounded text-[11px] transition ${
                          active
                            ? 'border border-violet-400 bg-violet-500/30 font-bold text-violet-100 ring-1 ring-violet-400'
                            : done
                              ? 'border border-emerald-500/40 bg-emerald-500/20 text-emerald-300'
                              : 'border border-slate-800 bg-[#07090e] text-slate-500 hover:border-slate-700'
                        }`}
                      >
                        {g}
                      </button>
                    );
                  })}
                </div>
                <div className="mt-1.5 flex items-center justify-between text-[10px] text-slate-400">
                  <span>
                    SIXTEEN₃:{' '}
                    <span className="text-amber-300">
                      {'{' +
                        ['N', 'T', 'F', 'B']
                          .filter((_, i) => (feedState.reentryState & (1 << i)) !== 0)
                          .join(',') +
                        '}'}
                    </span>{' '}
                    ({feedState.reentryOp})
                  </span>
                  <span className={feedState.torusNormVerified ? 'text-emerald-400' : 'text-rose-400'}>
                    x²+y²≡z² {feedState.torusNormVerified ? '✓' : '✗'}
                  </span>
                </div>
              </div>

              {feedState.foundP !== null && feedState.foundQ !== null && (
                <div className="mt-2.5 flex items-center gap-2 rounded-lg border border-emerald-500/40 bg-emerald-500/15 px-2.5 py-2 text-[11px] text-emerald-200">
                  <Sparkles className="h-3.5 w-3.5 shrink-0 text-emerald-300" />
                  <span className="truncate">
                    {feedState.foundP.toString()} × {feedState.foundQ.toString()} = {fmtBig(feedState.n, 16)}
                  </span>
                </div>
              )}
            </div>

            {/* 3D Manifold Row Legend */}
            <div className="rounded-xl border border-slate-800 bg-[#07090e] p-3 font-mono text-[11px]">
              <div className="mb-2 text-[10px] font-semibold uppercase tracking-wider text-slate-400">
                1-to-1 Torus Ring / Lattice Mapping (y = 0..31)
              </div>
              <div className="space-y-1 text-slate-300">
                <div className="flex justify-between">
                  <span className="text-emerald-300">y = 1..2 · Source Word N</span>
                  <span className="text-slate-500">bits 0..127 (B = ingested)</span>
                </div>
                <div className="flex justify-between">
                  <span className="text-cyan-300">y = 5 · (pₖ·qₖ) ⊕ N mod 2^{feedState.liftK}</span>
                  <span className="text-slate-500">Hensel parity check</span>
                </div>
                <div className="flex justify-between">
                  <span className="text-amber-300">y = 8,10,12,14 · Horn [u,v,p,q]</span>
                  <span className="text-slate-500">N open · T=1 · F=0 · B=probe</span>
                </div>
                <div className="flex justify-between">
                  <span className="text-violet-300">y = 16 · Y-Controller &amp; Reentry</span>
                  <span className="text-slate-500">14 glyphs + NTFB + Stark</span>
                </div>
                <div className="flex justify-between">
                  <span className="text-sky-300">y = 17..18 · 2-Adic Lift pₖ, qₖ</span>
                  <span className="text-slate-500">live coset inverse pair</span>
                </div>
                <div className="flex justify-between">
                  <span className="text-rose-300">y = 21..25 · Rotor [x,y,z] &amp; GCD</span>
                  <span className="text-slate-500">SIC chord + ⊤⊡ swallow</span>
                </div>
                <div className="flex justify-between">
                  <span className="text-indigo-300">y = 28..30 · Carried Torus Frames</span>
                  <span className="text-slate-500">Horn / Spindle / Open rad</span>
                </div>
              </div>
            </div>

            {/* Recent Exact Operations Ledger */}
            <div className="rounded-xl border border-slate-800 bg-[#07090e] p-3 font-mono text-[11px]">
              <div className="mb-1.5 flex items-center justify-between text-[10px] text-slate-400">
                <span>LIVE OPERATION LOG</span>
                <span>last {feedState.history.length} ticks</span>
              </div>
              <div className="max-h-48 space-y-1 overflow-y-auto pr-1">
                {feedState.history.length === 0 ? (
                  <div className="py-3 text-center text-slate-500">Press Step or Play to run operations.</div>
                ) : (
                  feedState.history.map((rec) => (
                    <div
                      key={rec.tick}
                      className={`rounded border px-2 py-1 text-[10px] ${
                        rec.exact
                          ? 'border-emerald-500/40 bg-emerald-500/10 text-emerald-200'
                          : 'border-slate-800/80 bg-[#0b101b] text-slate-300'
                      }`}
                    >
                      <div className="flex items-center justify-between text-slate-400">
                        <span>
                          #{rec.tick} · {rec.phase}
                        </span>
                        <span>gcd={rec.gcdWitness.slice(0, 10)}</span>
                      </div>
                      <div className="truncate text-slate-200">{rec.action}</div>
                    </div>
                  ))
                )}
              </div>
            </div>
          </div>
        </div>
      </div>

      {/* Live Horn Contraction Bit-Lanes (directly synced & interactive with 3D orbs) */}
      <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4">
        <div className="mb-3 flex flex-wrap items-center justify-between gap-2">
          <div className="flex items-center gap-2">
            <Cpu className="h-4 w-4 text-amber-400" />
            <div>
              <h3 className="text-sm font-semibold text-slate-100">
                Live Horn Contraction Domains (<code className="text-amber-300">u² - v² = N</code>)
              </h3>
              <p className="text-[11px] text-slate-400">
                Synced directly to rows y=8,10,12,14 in the 3D manifold. Click any trit bit here or in 3D to toggle &amp; contract ({feedState.hornBasis.length} joint residue rows).
                {!feedState.hornExactMode && ` Windowed mod 2^32 for ${feedState.width}-bit N.`}
              </p>
            </div>
          </div>

          <div className="font-mono text-xs text-slate-300">
            fixed bits: <span className="text-amber-300">{feedState.hornForcedCount}</span> · stack:{' '}
            <span className="text-cyan-300">{feedState.hornStack.length}</span>
          </div>
        </div>

        <div className="grid grid-cols-1 gap-2 md:grid-cols-2">
          {(['u', 'v', 'p', 'q'] as const).map((name, laneIdx) => {
            const lane = feedState.hornDomains[laneIdx];
            const [lo, hi] = feedState.hornRanges[laneIdx] ?? [0n, 0n];
            const rowY = HORN_ROWS_BY_LANE[laneIdx];
            return (
              <div
                key={name}
                className="rounded-lg border border-slate-800 bg-[#07090e] p-2.5 font-mono"
              >
                <div className="mb-1.5 flex items-center justify-between text-[11px]">
                  <span className="font-semibold text-slate-200">
                    {name} <span className="text-[10px] text-slate-500">(y={rowY})</span>
                  </span>
                  <span className="text-slate-400">
                    [{fmtBig(lo, 14)}, {fmtBig(hi, 14)}]
                  </span>
                </div>
                <div className="flex flex-wrap gap-1">
                  {[...lane].reverse().map((trit, revIdx) => {
                    const bitPos = lane.length - 1 - revIdx;
                    const isProbe =
                      feedState.lastProbe?.lane === laneIdx && feedState.lastProbe.bit === bitPos;
                    const isForced = forcedSet.has(`${laneIdx}:${bitPos}`);
                    return (
                      <button
                        key={bitPos}
                        type="button"
                        onClick={() => handleCellClick(bitPos, rowY)}
                        title={`${name}[${bitPos}] = ${trit === -1 ? 'open (N)' : trit} — click to probe`}
                        className={`flex h-5 w-5 items-center justify-center rounded text-[10px] font-semibold transition ${
                          isProbe || isForced
                            ? 'ring-2 ring-amber-400 '
                            : ''
                        }${
                          trit === 1
                            ? 'border border-emerald-500/40 bg-emerald-500/25 text-emerald-300 hover:bg-emerald-500/40'
                            : trit === 0
                              ? 'border border-rose-500/40 bg-rose-500/20 text-rose-300 hover:bg-rose-500/35'
                              : 'border border-blue-500/30 bg-blue-500/15 text-blue-300 hover:bg-blue-500/30'
                        }`}
                      >
                        {trit === -1 ? '·' : trit}
                      </button>
                    );
                  })}
                </div>
              </div>
            );
          })}
        </div>
      </div>

      {/* Odd-Coset Modular Wheel & Live Carried Torus Frame Winding Matrix */}
      <div className="grid grid-cols-1 gap-4 lg:grid-cols-12">
        {/* Odd-Coset Wheel */}
        <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4 lg:col-span-6">
          <div className="mb-3 flex items-center justify-between">
            <div>
              <h3 className="text-sm font-semibold text-slate-100">
                Odd-Coset Modular Wheel (<code className="text-cyan-300">pq ≡ N mod 2^{wheel.m}</code>)
              </h3>
              <p className="text-[11px] text-slate-400">
                Click any coset (1, 3, 5, 7) to seed the 2-adic lift register on that branch.
              </p>
            </div>
            <span className="font-mono text-xs text-emerald-400">
              {feedState.foundP
                ? `${feedState.foundP} × ${feedState.foundQ}`
                : feedState.isPrime
                  ? 'PRIME'
                  : wheel.smallFactor
                    ? `${wheel.smallFactor} × ${activeN / wheel.smallFactor}`
                    : `${wheel.width}b search`}
            </span>
          </div>

          <div className="grid grid-cols-1 gap-3 sm:grid-cols-12">
            <div className="flex items-center justify-center rounded-xl border border-slate-800/80 bg-[#07090e] p-2 sm:col-span-5">
              <svg viewBox="0 0 320 220" className="h-44 w-full max-w-[290px]">
                <circle cx="160" cy="110" r="74" fill="none" stroke="#1e293b" strokeWidth="1.5" />
                <circle
                  cx="160"
                  cy="110"
                  r="42"
                  fill="none"
                  stroke="#334155"
                  strokeDasharray="3 3"
                  strokeWidth="1"
                />
                <text x="160" y="104" textAnchor="middle" className="fill-slate-400 font-mono text-[9px]">
                  TORUS mod 2^{wheel.m}
                </text>
                <text x="160" y="119" textAnchor="middle" className="fill-cyan-300 font-mono text-[10px] font-semibold">
                  N ≡ {wheel.nMod.toString()}
                </text>
                {wheel.cosets.map((c, idx) => {
                  const angles = [-Math.PI * 0.72, -Math.PI * 0.28, Math.PI * 0.28, Math.PI * 0.72];
                  const colors = ['#22c55e', '#06b6d4', '#f59e0b', '#a855f7'];
                  const ang = angles[idx];
                  const col = colors[idx];
                  const isSel = activeCoset === c.coset;
                  const xOut = 160 + 74 * Math.cos(ang);
                  const yOut = 110 + 74 * Math.sin(ang);
                  const xIn = 160 + 42 * Math.cos(ang + 0.5);
                  const yIn = 110 + 42 * Math.sin(ang + 0.5);
                  const tx = 160 + 102 * Math.cos(ang);
                  const ty = 110 + 95 * Math.sin(ang);
                  return (
                    <g
                      key={c.coset}
                      onClick={() => handleCosetSelect(c.coset)}
                      className="cursor-pointer"
                    >
                      <line
                        x1={xOut}
                        y1={yOut}
                        x2={xIn}
                        y2={yIn}
                        stroke={col}
                        strokeWidth={isSel ? 2.6 : 1.3}
                        opacity={isSel ? 1 : 0.6}
                      />
                      <circle cx={xOut} cy={yOut} r={isSel ? 5.5 : 4} fill={col} />
                      <circle cx={xIn} cy={yIn} r="4" fill="#07090e" stroke={col} strokeWidth="2" />
                      <text x={tx} y={ty} textAnchor="middle" fill={col} className="font-mono text-[9px]">
                        p={c.coset}
                      </text>
                    </g>
                  );
                })}
              </svg>
            </div>

            <div className="overflow-hidden rounded-xl border border-slate-800/80 bg-[#07090e] sm:col-span-7">
              <table className="w-full text-left font-mono text-xs">
                <thead className="border-b border-slate-800 text-[10px] text-slate-400">
                  <tr>
                    <th className="px-2.5 py-2">Coset</th>
                    <th className="px-2.5 py-2">q mod 2^{wheel.m}</th>
                    <th className="px-2.5 py-2">Status</th>
                  </tr>
                </thead>
                <tbody className="divide-y divide-slate-800/60">
                  {wheel.cosets.map((c) => (
                    <tr
                      key={c.coset}
                      onClick={() => handleCosetSelect(c.coset)}
                      className={`cursor-pointer transition ${
                        activeCoset === c.coset ? 'bg-amber-500/10' : 'hover:bg-slate-800/40'
                      }`}
                    >
                      <td className="px-2.5 py-2 text-slate-200">
                        p ≡ {c.p.toString()}
                        {activeCoset === c.coset && (
                          <span className="ml-1.5 text-[10px] text-amber-300">●</span>
                        )}
                      </td>
                      <td className="px-2.5 py-2 text-amber-300">{c.q.toString()}</td>
                      <td className="px-2.5 py-2 text-emerald-400">{c.exact ? 'exact' : 'mismatch'}</td>
                    </tr>
                  ))}
                </tbody>
              </table>
            </div>
          </div>
        </div>

        {/* Live Carried Torus Frame (Synced to feedState.candP / candQ / tick) */}
        <div className="rounded-xl border border-slate-800/80 bg-[#0d111a] p-4 lg:col-span-6">
          <div className="mb-3 flex items-center justify-between">
            <div className="flex items-center gap-2">
              <Compass className="h-4 w-4 text-cyan-400" />
              <div>
                <h3 className="text-sm font-semibold text-slate-100">
                  Carried Torus Frames (Live <code className="text-cyan-300">(candP, candQ)</code>)
                </h3>
                <p className="text-[11px] text-slate-400">
                  Horn (1,1), Spindle (1,2), Open (2,1) synced to rows y=28..30 · det(M)=1 exact inverse
                </p>
              </div>
            </div>
            <span className="font-mono text-xs text-cyan-300">tick {feedState.torusFrame.tick}</span>
          </div>

          <div className="grid grid-cols-1 gap-3 sm:grid-cols-2">
            <div className="rounded-lg border border-slate-800 bg-[#07090e] p-2.5 font-mono text-[11px]">
              <div className="text-[10px] text-slate-500">
                WINDING MATRIX (tick {feedState.torusFrame.tick % 2 === 0 ? 'even' : 'odd'})
              </div>
              <div className="mt-1 text-cyan-300">
                [[{feedState.torusFrame.matrix[0][0]}, {feedState.torusFrame.matrix[0][1]}], [
                {feedState.torusFrame.matrix[1][0]}, {feedState.torusFrame.matrix[1][1]}]]
              </div>
              <div className="mt-2 text-[10px] text-slate-500">INVERSE MATRIX</div>
              <div className="mt-0.5 text-slate-300">
                [[{feedState.torusFrame.inverseMatrix[0][0]}, {feedState.torusFrame.inverseMatrix[0][1]}], [
                {feedState.torusFrame.inverseMatrix[1][0]}, {feedState.torusFrame.inverseMatrix[1][1]}]]
              </div>
              <div className="mt-2 text-[10px] text-emerald-400">
                inverse_verified: {feedState.torusFrame.inverseVerified ? 'true' : 'false'}
              </div>
            </div>

            <div className="space-y-1.5 font-mono text-[11px]">
              {feedState.torusFrame.frames.map((f, idx) => (
                <div
                  key={f.name}
                  className="flex items-center justify-between rounded-lg border border-slate-800 bg-[#07090e] px-2.5 py-2"
                >
                  <div>
                    <span className="font-semibold text-slate-200">{f.name}</span>{' '}
                    <span className="text-[10px] text-slate-500">
                      (R={f.R}, r={f.r}, y={28 + idx})
                    </span>
                  </div>
                  <div className="text-right">
                    <div className="text-[10px] text-amber-300">
                      rad ≡ {f.signedRadius.toString().slice(0, 10)}
                    </div>
                    <div
                      className={`text-[10px] ${
                        f.radialGcd > 1n && f.radialGcd < feedState.n
                          ? 'font-semibold text-emerald-400'
                          : 'text-slate-400'
                      }`}
                    >
                      gcd={f.radialGcd.toString()}
                    </div>
                  </div>
                </div>
              ))}
            </div>
          </div>
        </div>
      </div>
    </div>
  );
};
