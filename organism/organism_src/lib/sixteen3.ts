export type BitMask = number; // 0..15, N=1, T=2, F=4, B=8
export type FDEPair = [0 | 1, 0 | 1]; // [support, refutation]

export const BIT_N = 1;
export const BIT_T = 2;
export const BIT_F = 4;
export const BIT_B = 8;

export interface AtomMeta {
  bit: number;
  label: 'N' | 'T' | 'F' | 'B';
  vgiLabel: 'f' | 't' | 'F' | 'T';
  meaning: string;
  rgb: [number, number, number];
  mixRgb: [number, number, number];
  hex: string;
}

export const ATOMS: AtomMeta[] = [
  {
    bit: 1,
    label: 'N',
    vgiLabel: 'f',
    meaning: 'neither true nor false',
    rgb: [59, 130, 246],
    mixRgb: [0, 70, 170],
    hex: '#3b82f6',
  },
  {
    bit: 2,
    label: 'T',
    vgiLabel: 't',
    meaning: 'true only',
    rgb: [60, 210, 90],
    mixRgb: [0, 170, 70],
    hex: '#22c55e',
  },
  {
    bit: 4,
    label: 'F',
    vgiLabel: 'F',
    meaning: 'false only',
    rgb: [225, 70, 70],
    mixRgb: [180, 50, 50],
    hex: '#ef4444',
  },
  {
    bit: 8,
    label: 'B',
    vgiLabel: 'T',
    meaning: 'both true and false',
    rgb: [235, 215, 70],
    mixRgb: [210, 190, 70],
    hex: '#eab308',
  },
];

export const FDE_VALUES: Record<string, { label: 'N' | 'T' | 'F' | 'B'; mask: number; rgb: [number, number, number]; hex: string }> = {
  '0,0': { label: 'N', mask: 1, rgb: [58, 58, 72], hex: '#64748b' },
  '1,0': { label: 'T', mask: 2, rgb: [70, 225, 130], hex: '#22c55e' },
  '0,1': { label: 'F', mask: 4, rgb: [240, 90, 90], hex: '#ef4444' },
  '1,1': { label: 'B', mask: 8, rgb: [245, 215, 70], hex: '#eab308' },
};

export function fdeColor(v: number[]): [number, number, number] {
  const key = `${v[0] ? 1 : 0},${v[1] ? 1 : 0}`;
  return FDE_VALUES[key]?.rgb ?? [58, 58, 72];
}

export function fdeLabel(v: number[]): 'N' | 'T' | 'F' | 'B' {
  const key = `${v[0] ? 1 : 0},${v[1] ? 1 : 0}`;
  return FDE_VALUES[key]?.label ?? 'N';
}

export function fdeHex(v: number[]): string {
  const key = `${v[0] ? 1 : 0},${v[1] ? 1 : 0}`;
  return FDE_VALUES[key]?.hex ?? '#64748b';
}

export function maskToAtoms(mask: number): ('N' | 'T' | 'F' | 'B')[] {
  const out: ('N' | 'T' | 'F' | 'B')[] = [];
  if (mask & 1) out.push('N');
  if (mask & 2) out.push('T');
  if (mask & 4) out.push('F');
  if (mask & 8) out.push('B');
  return out;
}

export function maskToSetString(mask: number): string {
  const atoms = maskToAtoms(mask);
  return atoms.length ? `{${atoms.join(',')}}` : '∅';
}

export function maskToVgiString(mask: number): string {
  const out: string[] = [];
  if (mask & 8) out.push('T'); // B -> T
  if (mask & 4) out.push('F'); // F -> F
  if (mask & 2) out.push('t'); // T -> t
  if (mask & 1) out.push('f'); // N -> f
  return out.length ? `{${out.join(',')}}` : 'N(∅)';
}

// Kernel SIXTEEN_3 operations (verified against edge1/organism/lean_oracle.txt)
export const joinI = (a: number, b: number): number => (a | b) & 15;
export const meetI = (a: number, b: number): number => (a & b) & 15;

export const joinT = (a: number, b: number): number =>
  (((a | b) & (BIT_T | BIT_B)) | ((a & b) & (BIT_N | BIT_F))) & 15;

export const meetT = (a: number, b: number): number =>
  (((a & b) & (BIT_T | BIT_B)) | ((a | b) & (BIT_N | BIT_F))) & 15;

export const joinF = (a: number, b: number): number =>
  (((a | b) & (BIT_F | BIT_B)) | ((a & b) & (BIT_N | BIT_T))) & 15;

export const meetF = (a: number, b: number): number =>
  (((a & b) & (BIT_F | BIT_B)) | ((a | b) & (BIT_N | BIT_T))) & 15;

// Lifted FOUR negation: swaps T (2) <-> F (4), preserves N (1) and B (8)
export const negFour = (a: number): number =>
  ((a & (BIT_N | BIT_B)) | ((a & BIT_T) << 1) | ((a & BIT_F) >> 1)) & 15;

export const leI = (a: number, b: number): boolean => (a & b) === a;
export const leT = (a: number, b: number): boolean => joinT(a, b) === b;
export const leF = (a: number, b: number): boolean => joinF(a, b) === b;

export const TRANSFORMATION_OPS: { id: number; name: string; symbol: string; fn: (a: number, b: number) => number }[] = [
  { id: 0, name: 'join_i', symbol: '⊔ᵢ', fn: joinI },
  { id: 1, name: 'meet_i', symbol: '⊓ᵢ', fn: meetI },
  { id: 2, name: 'join_t', symbol: '⊔ₜ', fn: joinT },
  { id: 3, name: 'meet_t', symbol: '⊓ₜ', fn: meetT },
  { id: 4, name: 'join_f', symbol: '⊔_f', fn: joinF },
  { id: 5, name: 'meet_f', symbol: '⊓_f', fn: meetF },
  { id: 6, name: 'neg', symbol: '¬', fn: (a) => negFour(a) },
];

export function mixColor(s: number, k = 1.0): [number, number, number] {
  let r = 0;
  let g = 0;
  let b = 0;
  for (const atom of ATOMS) {
    if (s & atom.bit) {
      r += atom.mixRgb[0];
      g += atom.mixRgb[1];
      b += atom.mixRgb[2];
    }
  }
  return [
    Math.min(255, Math.floor(Math.min(r, 255) * k)),
    Math.min(255, Math.floor(Math.min(g, 255) * k)),
    Math.min(255, Math.floor(Math.min(b, 255) * k)),
  ];
}

export function scaleRgb(c: [number, number, number], k: number): [number, number, number] {
  return [
    Math.min(255, Math.max(0, Math.floor(c[0] * k))),
    Math.min(255, Math.max(0, Math.floor(c[1] * k))),
    Math.min(255, Math.max(0, Math.floor(c[2] * k))),
  ];
}
