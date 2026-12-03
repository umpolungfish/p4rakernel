import React, { useState } from 'react';
import { Activity, Compass, FileJson, GitBranch, Grid, Sparkles } from 'lucide-react';
import { OrganismReturn, synthesizeOrganismRun } from './lib/organismReceipt';
import { maskToSetString } from './lib/sixteen3';
import { AmoebaView } from './components/AmoebaView';
import { ColonyDetailView } from './components/ColonyDetailView';
import { FreeExploreView } from './components/FreeExploreView';
import { LifeView } from './components/LifeView';
import { TorusFeedView } from './components/TorusFeedView';
import { ReceiptModal } from './components/ReceiptModal';

type TabId = 'amoeba' | 'explore' | 'life' | 'colony' | 'torus';

const TABS: { id: TabId; label: string; sub: string; icon: React.ReactNode }[] = [
  { id: 'amoeba', label: 'Amoeba', sub: 'evolve', icon: <Activity className="h-3.5 w-3.5" /> },
  { id: 'explore', label: 'Free Explore', sub: 'synthesis', icon: <Sparkles className="h-3.5 w-3.5" /> },
  { id: 'life', label: 'SIXTEEN₃ Life', sub: 'life · nlife', icon: <Grid className="h-3.5 w-3.5" /> },
  { id: 'colony', label: 'Colony & Cycle', sub: 'replay --detail', icon: <GitBranch className="h-3.5 w-3.5" /> },
  { id: 'torus', label: 'Feed & Torus', sub: 'feed · horn', icon: <Compass className="h-3.5 w-3.5" /> },
];

export function App() {
  const [activeTab, setActiveTab] = useState<TabId>('amoeba');
  const [receipt, setReceipt] = useState<OrganismReturn>(() =>
    synthesizeOrganismRun(12, 8, true),
  );
  const [modalOpen, setModalOpen] = useState(false);

  return (
    <div className="min-h-screen bg-[#07090e] text-slate-100">
      {/* Top Navigation */}
      <header className="sticky top-0 z-30 border-b border-slate-800/80 bg-[#07090e]/95 backdrop-blur">
        <div className="mx-auto flex max-w-7xl flex-wrap items-center justify-between gap-3 px-4 py-3">
          <div className="flex items-center gap-2.5">
            <div className="flex h-7 w-7 items-center justify-center rounded-lg border border-amber-500/40 bg-amber-500/15 font-mono text-xs font-bold text-amber-300">
              B
            </div>
            <div>
              <span className="text-sm font-semibold tracking-tight text-slate-100">
                p4rakernel
              </span>
              <span className="text-sm font-normal text-slate-500">/organism</span>
            </div>
          </div>

          <nav className="flex flex-wrap items-center gap-1.5">
            {TABS.map((tab) => {
              const active = activeTab === tab.id;
              return (
                <button
                  key={tab.id}
                  onClick={() => setActiveTab(tab.id)}
                  className={`inline-flex items-center gap-1.5 rounded-lg border px-3 py-1.5 text-xs font-medium transition ${
                    active
                      ? 'border-amber-500/50 bg-amber-500/15 text-amber-200'
                      : 'border-transparent text-slate-400 hover:border-slate-800 hover:bg-slate-900 hover:text-slate-200'
                  }`}
                >
                  {tab.icon}
                  <span>{tab.label}</span>
                  <span className="hidden font-mono text-[10px] text-slate-500 sm:inline">
                    {tab.sub}
                  </span>
                </button>
              );
            })}
          </nav>

          <button
            onClick={() => setModalOpen(true)}
            className="inline-flex items-center gap-2 rounded-lg border border-cyan-500/35 bg-cyan-500/10 px-3 py-1.5 font-mono text-xs text-cyan-200 transition hover:bg-cyan-500/20"
          >
            <FileJson className="h-3.5 w-3.5" />
            <span>
              {receipt.nodes.length} nodes · mask {receipt.source} {maskToSetString(receipt.source)}
            </span>
          </button>
        </div>
      </header>

      {/* Main Content */}
      <main className="mx-auto max-w-7xl px-4 py-5">
        {activeTab === 'amoeba' && (
          <AmoebaView receipt={receipt} onGenerateRun={setReceipt} />
        )}
        {activeTab === 'explore' && (
          <FreeExploreView onSnapshotReceipt={setReceipt} />
        )}
        {activeTab === 'life' && <LifeView receipt={receipt} />}
        {activeTab === 'colony' && <ColonyDetailView receipt={receipt} />}
        {activeTab === 'torus' && <TorusFeedView receipt={receipt} />}
      </main>

      <ReceiptModal
        open={modalOpen}
        onClose={() => setModalOpen(false)}
        onLoadReceipt={setReceipt}
      />
    </div>
  );
}

export default App;
