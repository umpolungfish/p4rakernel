import React, { useEffect, useRef, useState } from 'react';
import { Pause, Play, RotateCcw, SkipBack, SkipForward } from 'lucide-react';
import type { OrganismCycleTrace } from '../engine/organism';

interface OrganismPixelVisualizerProps {
  trace: OrganismCycleTrace;
  onFrameChange?: (mask: number) => void;
}

const WIDTH = 320;
const HEIGHT = 320;
const TILE = 2;

const RAILS = [
  { bit: 1, label: 'N', color: '#94a3b8' },
  { bit: 2, label: 'T', color: '#34d399' },
  { bit: 4, label: 'F', color: '#fb7185' },
  { bit: 8, label: 'B', color: '#fbbf24' },
] as const;

function drawStatePixel(
  context: CanvasRenderingContext2D,
  x: number,
  y: number,
  mask: number
) {
  context.fillStyle = '#101722';
  context.fillRect(x, y, TILE, TILE);

  const positions = [
    [x, y],
    [x + 1, y],
    [x, y + 1],
    [x + 1, y + 1],
  ];

  RAILS.forEach((rail, index) => {
    if ((mask & rail.bit) === 0) return;
    const position = positions[index];
    context.fillStyle = rail.color;
    context.fillRect(position[0], position[1], 1, 1);
  });
}

function drawMaskBlock(
  context: CanvasRenderingContext2D,
  x: number,
  y: number,
  size: number,
  mask: number
) {
  const half = size / 2;
  RAILS.forEach((rail, index) => {
    if ((mask & rail.bit) === 0) return;
    const dx = index % 2 === 0 ? 0 : half;
    const dy = index < 2 ? 0 : half;
    context.fillStyle = rail.color;
    context.fillRect(x + dx, y + dy, half - 2, half - 2);
  });
}

export const OrganismPixelVisualizer: React.FC<OrganismPixelVisualizerProps> = ({
  trace,
  onFrameChange,
}) => {
  const canvasRef = useRef<HTMLCanvasElement>(null);
  const [frame, setFrame] = useState(0);
  const [playing, setPlaying] = useState(false);
  const [speed, setSpeed] = useState(1);

  const compartments = trace.compartments;
  const lastFrame = Math.max(0, compartments.length - 1);
  const current = compartments[Math.min(frame, lastFrame)];
  const currentMask = current?.mask ?? trace.initialMask;

  useEffect(() => {
    setFrame(0);
    setPlaying(false);
  }, [trace]);

  useEffect(() => {
    onFrameChange?.(currentMask);
  }, [currentMask, onFrameChange]);

  useEffect(() => {
    if (!playing) return;
    if (frame >= lastFrame) {
      setPlaying(false);
      return;
    }
    const timeout = window.setTimeout(() => setFrame((value) => value + 1), 900 / speed);
    return () => window.clearTimeout(timeout);
  }, [playing, frame, lastFrame, speed]);

  useEffect(() => {
    const canvas = canvasRef.current;
    const context = canvas?.getContext('2d');
    if (!canvas || !context) return;

    context.imageSmoothingEnabled = false;
    context.fillStyle = '#07090e';
    context.fillRect(0, 0, WIDTH, HEIGHT);

    // A faint square lattice makes the rendered cells read as pixels.
    context.fillStyle = '#111923';
    for (let x = 0; x < WIDTH; x += 16) {
      for (let y = 0; y < HEIGHT; y += 16) {
        context.fillRect(x, y, 1, 1);
      }
    }

    const visible = compartments.slice(0, frame + 1);
    const outerInset = 8;
    const innerInset = 144;
    const ringStep = compartments.length > 1
      ? (innerInset - outerInset) / (compartments.length - 1)
      : 0;

    visible.forEach((compartment, index) => {
      const inset = Math.round(outerInset + index * ringStep);
      const edge = WIDTH - inset - TILE;
      const mask = compartment.mask;

      // Every ring is one actual organism compartment from the trace.
      for (let x = inset; x <= edge; x += TILE) {
        drawStatePixel(context, x, inset, mask);
        drawStatePixel(context, x, edge, mask);
      }
      for (let y = inset + TILE; y < edge; y += TILE) {
        drawStatePixel(context, inset, y, mask);
        drawStatePixel(context, edge, y, mask);
      }

      if (index === frame) {
        context.strokeStyle = '#f8fafc';
        context.lineWidth = 1;
        context.strokeRect(
          inset - 3,
          inset - 3,
          WIDTH - 2 * inset + 6,
          HEIGHT - 2 * inset + 6
        );
      }
    });

    // The center pixel is the state at the current playback frame.
    const coreSize = 32;
    drawMaskBlock(
      context,
      WIDTH / 2 - coreSize / 2,
      HEIGHT / 2 - coreSize / 2,
      coreSize,
      currentMask
    );
    context.strokeStyle = '#64748b';
    context.lineWidth = 1;
    context.strokeRect(
      WIDTH / 2 - coreSize / 2 - 3,
      HEIGHT / 2 - coreSize / 2 - 3,
      coreSize + 6,
      coreSize + 6
    );
  }, [compartments, frame, currentMask]);

  const stepBack = () => {
    setPlaying(false);
    setFrame((value) => Math.max(0, value - 1));
  };

  const stepForward = () => {
    setPlaying(false);
    setFrame((value) => Math.min(lastFrame, value + 1));
  };

  const restart = () => {
    setPlaying(false);
    setFrame(0);
  };

  const togglePlayback = () => {
    if (frame >= lastFrame) setFrame(0);
    setPlaying((value) => !value);
  };

  return (
    <section className="rounded-lg border border-slate-800/80 bg-[#0c1017] p-5">
      <div className="flex flex-wrap items-start justify-between gap-3 mb-4">
        <div>
          <h2 className="text-base font-semibold text-slate-100">Organism · Pixel Growth View</h2>
          <p className="mt-1 text-xs text-slate-400">
            Each nested pixel ring is a retained SIXTEEN_3 compartment from the organism trace.
          </p>
        </div>
        <div className="flex items-center gap-2 rounded border border-slate-800 bg-[#07090e] px-2.5 py-1.5 font-mono text-xs tabular-nums">
          <span className="text-slate-500">FRAME</span>
          <span className="text-amber-300">{compartments.length ? frame + 1 : 0}</span>
          <span className="text-slate-600">/</span>
          <span className="text-slate-300">{compartments.length}</span>
        </div>
      </div>

      <div className="grid grid-cols-1 lg:grid-cols-[minmax(0,1fr)_260px] gap-5 items-center">
        <div className="rounded-md border border-slate-800 bg-[#07090e] p-2">
          <canvas
            ref={canvasRef}
            width={WIDTH}
            height={HEIGHT}
            role="img"
            aria-label={\`Pixel rendering of organism growth frame \${frame + 1}, state mask \${currentMask}\`}
            className="block w-full max-w-[560px] mx-auto h-auto [image-rendering:pixelated]"
          />
        </div>

        <div className="space-y-4">
          <div className="rounded border border-slate-800 bg-[#07090e] p-3">
            <div className="text-[10px] uppercase tracking-wider text-slate-500 font-mono mb-2">Current compartment</div>
            <div className="flex items-center justify-between gap-2">
              <span className="text-sm font-semibold text-slate-100">{current?.phase ?? 'No growth frame'}</span>
              <span className="font-mono text-lg font-bold text-amber-300">{currentMask.toString(16).toUpperCase()}</span>
            </div>
            <div className="mt-1 text-[11px] font-mono text-slate-500">
              {current?.label ?? '∅'} · depth {current?.depth ?? 0}
            </div>
            <div className="mt-3 grid grid-cols-4 gap-1.5">
              {RAILS.map((rail) => {
                const active = (currentMask & rail.bit) !== 0;
                return (
                  <div
                    key={rail.label}
                    className="rounded border px-1.5 py-2 text-center font-mono text-[11px]"
                    style={{
                      borderColor: active ? rail.color : '#253041',
                      color: active ? rail.color : '#64748b',
                      backgroundColor: active ? \`\${rail.color}18\` : '#0c1017',
                    }}
                  >
                    {rail.label}
                  </div>
                );
              })}
            </div>
            <div className="mt-3 flex items-center justify-between border-t border-slate-800 pt-2 text-[11px] font-mono">
              <span className="text-slate-500">Evidence [support, refutation]</span>
              <span className="text-slate-200">
                [{current?.evidence.support ?? 0},{current?.evidence.refutation ?? 0}]
              </span>
            </div>
          </div>

          <div className="space-y-2">
            <div className="flex items-center justify-between gap-2">
              <span className="text-[11px] uppercase tracking-wider text-slate-500 font-mono">Playback</span>
              <label className="flex items-center gap-2 text-[11px] font-mono text-slate-400">
                <span>Speed</span>
                <select
                  value={speed}
                  onChange={(event) => setSpeed(Number(event.target.value))}
                  className="rounded border border-slate-700 bg-[#07090e] px-2 py-1 text-slate-200"
                  aria-label="Pixel playback speed"
                >
                  <option value={0.5}>0.5×</option>
                  <option value={1}>1×</option>
                  <option value={2}>2×</option>
                  <option value={4}>4×</option>
                </select>
              </label>
            </div>
            <div className="flex items-center gap-2">
              <button
                type="button"
                onClick={restart}
                className="rounded border border-slate-700 bg-[#07090e] p-2 text-slate-300 hover:text-white"
                aria-label="Restart organism playback"
              >
                <RotateCcw className="w-4 h-4" />
              </button>
              <button
                type="button"
                onClick={stepBack}
                disabled={frame === 0}
                className="rounded border border-slate-700 bg-[#07090e] p-2 text-slate-300 hover:text-white disabled:opacity-30"
                aria-label="Previous organism frame"
              >
                <SkipBack className="w-4 h-4" />
              </button>
              <button
                type="button"
                onClick={togglePlayback}
                className="flex-1 inline-flex items-center justify-center gap-2 rounded border border-amber-500/40 bg-amber-500/15 px-3 py-2 text-xs font-semibold text-amber-200 hover:bg-amber-500/25"
              >
                {playing ? <Pause className="w-4 h-4" /> : <Play className="w-4 h-4" />}
                {playing ? 'Pause' : frame >= lastFrame ? 'Replay' : 'Play'}
              </button>
              <button
                type="button"
                onClick={stepForward}
                disabled={frame >= lastFrame}
                className="rounded border border-slate-700 bg-[#07090e] p-2 text-slate-300 hover:text-white disabled:opacity-30"
                aria-label="Next organism frame"
              >
                <SkipForward className="w-4 h-4" />
              </button>
            </div>
            <input
              type="range"
              min={0}
              max={lastFrame}
              step={1}
              value={frame}
              onChange={(event) => {
                setPlaying(false);
                setFrame(Number(event.target.value));
              }}
              className="w-full accent-amber-400"
              aria-label="Organism playback position"
            />
            <div className="flex justify-between text-[10px] font-mono text-slate-600">
              <span>ORIGIN</span>
              <span>GROWTH HISTORY</span>
              <span>FRONTIER</span>
            </div>
          </div>
        </div>
      </div>

      <div className="mt-4 flex flex-wrap items-center gap-2 border-t border-slate-800 pt-3">
        <span className="mr-1 text-[10px] uppercase tracking-wider text-slate-500 font-mono">Retained frames</span>
        {compartments.map((compartment, index) => (
          <button
            key={compartment.id}
            type="button"
            onClick={() => {
              setPlaying(false);
              setFrame(index);
            }}
            title={\`Frame \${index + 1}: \${compartment.phase} · mask \${compartment.mask}\`}
            className={\`rounded border px-2 py-1.5 text-[11px] font-mono transition-colors \${
              frame === index
                ? 'border-amber-500/60 bg-amber-500/10 text-amber-200'
                : 'border-slate-800 bg-[#07090e] text-slate-400 hover:border-slate-600'
            }\`}
          >
            {index + 1} · {compartment.mask.toString(16).toUpperCase()}
          </button>
        ))}
      </div>
    </section>
  );
};

export default OrganismPixelVisualizer;
