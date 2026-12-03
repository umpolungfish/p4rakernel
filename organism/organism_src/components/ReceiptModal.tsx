import React, { useState } from 'react';
import { FileJson, Upload, X } from 'lucide-react';
import {
  OrganismReturn,
  parseOrganismReturn,
  synthesizeOrganismRun,
} from '../lib/organismReceipt';

interface ReceiptModalProps {
  open: boolean;
  onClose: () => void;
  onLoadReceipt: (receipt: OrganismReturn) => void;
}

export const ReceiptModal: React.FC<ReceiptModalProps> = ({
  open,
  onClose,
  onLoadReceipt,
}) => {
  const [jsonText, setJsonText] = useState('');
  const [error, setError] = useState<string | null>(null);

  if (!open) return null;

  const handleFile = async (e: React.ChangeEvent<HTMLInputElement>) => {
    const file = e.target.files?.[0];
    if (!file) return;
    try {
      const text = await file.text();
      const parsed = parseOrganismReturn(text, file.name);
      setError(null);
      onLoadReceipt(parsed);
      onClose();
    } catch (err) {
      setError(err instanceof Error ? err.message : 'Failed to parse JSON receipt.');
    }
  };

  const handlePasteSubmit = () => {
    try {
      const parsed = parseOrganismReturn(jsonText, 'pasted-return.json');
      setError(null);
      onLoadReceipt(parsed);
      onClose();
    } catch (err) {
      setError(err instanceof Error ? err.message : 'Invalid return.json payload.');
    }
  };

  return (
    <div className="fixed inset-0 z-50 flex items-center justify-center bg-black/75 p-4 backdrop-blur-sm">
      <div className="w-full max-w-xl rounded-2xl border border-slate-800 bg-[#0d111a] p-5 shadow-2xl">
        <div className="flex items-center justify-between border-b border-slate-800 pb-3">
          <div className="flex items-center gap-2">
            <FileJson className="h-4 w-4 text-amber-400" />
            <h3 className="text-sm font-semibold text-slate-100">
              Load Organism Receipt (<code className="text-amber-300">return.json</code>)
            </h3>
          </div>
          <button
            onClick={onClose}
            className="rounded-lg p-1 text-slate-400 transition hover:bg-slate-800 hover:text-slate-100"
          >
            <X className="h-4 w-4" />
          </button>
        </div>

        <div className="mt-4 space-y-4 text-xs">
          <div>
            <div className="mb-2 font-medium text-slate-300">Synthesize Reference Run</div>
            <div className="flex flex-wrap gap-2">
              <button
                onClick={() => {
                  onLoadReceipt(synthesizeOrganismRun(12, 8, true));
                  onClose();
                }}
                className="rounded-lg border border-amber-500/40 bg-amber-500/15 px-3 py-1.5 font-mono text-amber-200 hover:bg-amber-500/25"
              >
                12-step VGI (72 actions)
              </button>
              <button
                onClick={() => {
                  onLoadReceipt(synthesizeOrganismRun(32, 8, true));
                  onClose();
                }}
                className="rounded-lg border border-emerald-500/40 bg-emerald-500/15 px-3 py-1.5 font-mono text-emerald-200 hover:bg-emerald-500/25"
              >
                32-step VGI (192 actions)
              </button>
              <button
                onClick={() => {
                  onLoadReceipt(synthesizeOrganismRun(12, 8, false));
                  onClose();
                }}
                className="rounded-lg border border-slate-700 bg-slate-800/70 px-3 py-1.5 font-mono text-slate-200 hover:bg-slate-700"
              >
                Exact Native Control
              </button>
            </div>
          </div>

          <div className="border-t border-slate-800 pt-3">
            <label className="flex cursor-pointer items-center justify-center gap-2 rounded-xl border border-dashed border-slate-700 bg-[#07090e] p-4 text-slate-300 transition hover:border-amber-500/50 hover:text-amber-200">
              <Upload className="h-4 w-4" />
              <span>Upload return.json from measurements/organism_cli/runs/</span>
              <input
                type="file"
                accept=".json,application/json"
                onChange={handleFile}
                className="hidden"
              />
            </label>
          </div>

          <div>
            <div className="mb-1.5 font-medium text-slate-300">Or Paste JSON Receipt</div>
            <textarea
              value={jsonText}
              onChange={(e) => setJsonText(e.target.value)}
              rows={5}
              placeholder='{"source": 8, "nodes": [...], "actions": [...]}'
              className="w-full rounded-lg border border-slate-800 bg-[#07090e] p-2.5 font-mono text-[11px] text-slate-200 focus:border-amber-500/50 focus:outline-none"
            />
            {error && <p className="mt-1 font-mono text-[11px] text-rose-400">{error}</p>}
            <div className="mt-2 flex justify-end">
              <button
                onClick={handlePasteSubmit}
                disabled={!jsonText.trim()}
                className="rounded-lg border border-amber-500/50 bg-amber-500/20 px-4 py-1.5 font-medium text-amber-200 transition hover:bg-amber-500/30 disabled:opacity-40"
              >
                Parse &amp; Load
              </button>
            </div>
          </div>
        </div>
      </div>
    </div>
  );
};
