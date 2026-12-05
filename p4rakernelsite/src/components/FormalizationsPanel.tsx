import React from 'react';
import {
  ExternalLink, Landmark, Binary, Boxes, Cpu, FileText, BookOpen,
  Award, Compass,
} from 'lucide-react';

const GITHUB_OWNER = 'umpolungfish';

const repo = (name: string) => `https://github.com/${GITHUB_OWNER}/${name}`;

interface Collection {
  name: string;
  repoName: string;
  icon: React.ComponentType<{ className?: string }>;
  tag: string;
  description: string;
  highlights: string[];
}

const COLLECTIONS: Collection[] = [
  {
    name: 'p4rakernel',
    repoName: 'p4rakernel',
    icon: Cpu,
    tag: 'Lean kernel fork',
    description:
      'The Lean 4 kernel fork supplying the native SIXTEEN_3 carrier: checked re-entry declarations, dialetheic mode controls, and the workbench that powers this site.',
    highlights: [
      'Native trilattice operations in the kernel',
      'Re-entry makes monotone carrier maps available as stored fixed values',
      'GitHub Pages workbench (this site) built from the repository',
    ],
  },
  {
    name: 'p4ramill corpus',
    repoName: 'p4rakernel',
    icon: Boxes,
    tag: 'Lean corpus',
    description:
      'The executable corpus on the SIXTEEN_3 carrier: lattice programs, temporal signals, S/K/I combinators, fixed-point bounds, and certified cycles, alongside arithmetic and geometric constructions.',
    highlights: [
      'Hundreds of Lean modules indexed in the Corpus tab',
      'Axiom audits and axiom-free core',
      'Executable combinator interface with certified transients and periods',
    ],
  },
  {
    name: 'yang-mills-lean4',
    repoName: 'yang-mills-lean4',
    icon: Landmark,
    tag: 'Clay-scale formalization',
    description:
      'The four-dimensional Yang-Mills mass-gap program in Lean 4, and the home of the completed Stark resolution at d = 2048.',
    highlights: [
      'Route A contraction constant q = (27/52)^2 formalized',
      'Volume-independent spectral weld with blocking n0(Delta)',
      'Stark theorem at F = Q(sqrt(4190205)): h = 64, L\'(0, chi) = 64 log eps',
    ],
  },
  {
    name: 'MoDoT',
    repoName: 'MoDoT',
    icon: Binary,
    tag: 'IMASM kernel',
    description:
      'The IMASM token kernel (imasm_core): the one kernel of tokens, registers, and machines behind the 16-valued re-entrant trilattice machine, shared by the G-mOMonadOS build.',
    highlights: [
      'imasm_core: no_std token, register, and graph engine',
      'Reg16_3 Belnap-bit registers checked bit-for-bit on CPU and device',
      'Protocol closure, cycle verdicts, and lattice flow reports',
    ],
  },
  {
    name: 'Manuscripts & proofs',
    repoName: 'ig-docs-private',
    icon: FileText,
    tag: 'Documentation',
    description:
      'The manuscript corpus behind the formalizations: the Stark theorem at d = 2048, SIC-POVM dual frames, the spectral weld, trilattice holography, and the full Imscribing Grammar papers.',
    highlights: [
      'Twelve+ submission-ready LaTeX manuscripts',
      'Numerical certificates to twelve significant digits',
      'Private review mirror; public releases follow acceptance',
    ],
  },
  {
    name: 'Organism',
    repoName: 'p4rakernel',
    icon: BookOpen,
    tag: 'Runtime',
    description:
      'The native dialetheic organism: a pixels/CLI runtime that grows branches, judges observations, and revises its transformation, judgment, and generation programs on the retained B-to-B bodies.',
    highlights: [
      'VGI learner over the kernel-retained bodies',
      'Complete build, execution, state-return, and testing workflow',
      'Interfaces the ququart membrane runtime label equivalence',
    ],
  },
];

interface Program {
  name: string;
  status: string;
  statusTone: 'done' | 'active';
  description: string;
  entry: string;
  search: string;
}

const PROGRAMS: Program[] = [
  {
    name: 'Rank-1 abelian Stark theorem at d = 2048',
    status: 'Complete, machine-checked, 0 sorries',
    statusTone: 'done',
    description:
      'The showcase result: at F = Q(sqrt(4190205)) the full arithmetic payload is proved in Lean 4 + Mathlib with an axiom audit: class number h = 64 via an exhaustive kernel-certified census of 796 reduced forms in 128 reduction cycles, the Dedekind zeta factorization, the Kronecker limit identity (the log-sine sum equals 128 log eps to twelve significant digits), the Gauss sum tau = +sqrt(D), L\'(0, chi) = 64 log eps, the abelian splitting field Q(sqrt(2045), sqrt(2049)), and the unconditional SIC-POVM orbit of 4^11 = 2048^2. The proof itself is general, not instance-bound: the completed-L functional equation plus Dirichlet\'s class number formula give L\'(0, chi) = h(F) log eps for every real quadratic field, and the S-form Stark identity is discharged by u = eps^(-h(F)) over the rank-1 unit group of Q. The d = 2048 field is where each general engine (census, form-to-class injection, ideal counting, Gauss sum) is kernel-certified end-to-end.',
    entry: 'yang-mills-lean4',
    search: 'Stark',
  },
  {
    name: 'Birch and Swinnerton-Dyer, conductor-11 class',
    status: 'Module family, 23+ files',
    statusTone: 'active',
    description:
      'A sustained BSD program across the conductor-11 isogeny class: the 11a1 curve with its torsion, rank, and leading-term normal forms, the isogenous 11a3 through the cubic 2-descent number field K = Q[X]/(X^3 - 2X^2 + 2), Selmer-2 analysis, W11a1 descent, Hecke base, modularity, Fourier and analytic sides, arithmetic-geometry and global bridges, resolution and complete-witness modules.',
    entry: 'p4ramill: Imscribing/Millennium/BSD*.lean, TrilatticeBSD*.lean',
    search: 'BSD',
  },
  {
    name: 'Collatz',
    status: 'Module family, spread across the corpus',
    statusTone: 'active',
    description:
      'The operationalized Collatz program: the lift and depth machinery, proof skeletons, slack and deviation censuses, operator norms, and branch Perron analysis. The material lives across the Millennium and Erdos trees, not one directory.',
    entry: 'p4ramill: LiftCollatz.lean, Imscribing/CollatzOperationalized.lean',
    search: 'Collatz',
  },
  {
    name: 'Navier-Stokes',
    status: 'Module family, NS*.lean',
    statusTone: 'active',
    description:
      'The NS program carries its own module family: NS.lean, NS_Resolution, NS_Witness and NS_Mathematical_Witness, NS_CriticalBound, NS_Seige, the ZFC-theta and ABC-theta bridges, plus kernel re-entry audits, regularity witnesses, and the criticality scaffolds and gate checks in the Ob3ects tree.',
    entry: 'p4ramill: NS_*.lean, Imscribing/Millennium/NS*.lean',
    search: 'NS',
  },
  {
    name: 'Yang-Mills mass gap',
    status: 'Program, yang-mills-lean4',
    statusTone: 'active',
    description:
      'Two independent routes formalized: algebraic spectral decoupling (Feshbach-Schur gap theorem, q = (27/52)^2, kappa = 2 log(52/27)) and a constructive continuum limit, welded by the volume-independent blocking argument.',
    entry: 'yang-mills-lean4',
    search: 'Yang',
  },
  {
    name: 'SIC-POVM / Zauner',
    status: 'Module family, 48+ Millennium files',
    statusTone: 'active',
    description:
      'The d = 2048 orbit is unconditional (featured in the Stark result); the surrounding program develops the four-valued Belnap-native treatment of Weyl-Heisenberg covariance and the moduli/conductor theory of SIC fields.',
    entry: 'p4ramill: Imscribing/Millennium/*SIC*',
    search: 'Zauner',
  },
  {
    name: 'Erdos programs',
    status: 'Module family, 200+ files',
    statusTone: 'active',
    description:
      'A machine-checked reduction of the Erdos arithmetic-progression conjecture uniform in k, the 710 limit envelope, Erdos-Szekeres, and the ABC program with spectral readings and champion bounds.',
    entry: 'p4ramill: Imscribing/Erdos/, ABC.lean',
    search: 'Erdos',
  },
];

const statusColor = (tone: Program['statusTone']) =>
  tone === 'done'
    ? 'text-emerald-300 border-emerald-500/40 bg-emerald-500/10'
    : 'text-cyan-300 border-cyan-500/40 bg-cyan-500/10';

export const FormalizationsPanel: React.FC = () => {
  return (
    <div className="space-y-5">
      <section className="rounded border border-amber-500/40 bg-amber-500/5 p-5">
        <div className="flex items-center gap-2.5">
          <span className="w-8 h-8 rounded border border-amber-500/40 bg-amber-500/10 flex items-center justify-center text-amber-300">
            <Award className="w-4 h-4" />
          </span>
          <div>
            <h2 className="text-base font-semibold text-slate-100">Start here: the Stark theorem</h2>
            <span className={`text-[11px] font-mono border rounded px-1.5 py-0.5 ${statusColor('done')}`}>
              complete and machine-checked
            </span>
          </div>
        </div>
        <p className="mt-3 text-sm text-slate-300 max-w-4xl">
          The completed result of the program, and the recommended entry point into the corpus:
          the rank-1 abelian Stark theorem over Q, resolved in full at the real quadratic field
          F = Q(sqrt(4190205)) with dimension d = 2048. Every statement is a Lean 4 + Mathlib
          theorem; none carries a hypothesis left uncharged. From there, the conjecture programs
          below are discoverable in the same corpus, all carried by the same kernel carrier and
          audited with the same tooling.
        </p>
        <div className="mt-3 rounded border border-slate-800/80 bg-[#07090e]/60 p-4">
          <h3 className="text-xs font-semibold uppercase tracking-wide text-slate-400">
            The general proof architecture, not just the instance
          </h3>
          <ol className="mt-2 list-decimal list-inside space-y-1.5 text-sm text-slate-400">
            <li>
              <span className="text-slate-200">Functional equation (character-level, general).</span>{' '}
              For any primitive even quadratic Dirichlet character, the completed L-function
              Lambda(s, chi) = (D/pi)^(s/2) Gamma(s/2) L(s, chi) satisfies Lambda(1-s, chi) =
              Lambda(s, chi). Expanding at s = 0 gives Lambda(0, chi) = 2 L'(0, chi); evaluating
              at s = 1 gives Lambda(1, chi) = sqrt(D) L(1, chi). No instance data enters.
            </li>
            <li>
              <span className="text-slate-200">Class number formula (field-level, general).</span>{' '}
              For every real quadratic field, Dirichlet's class number formula converts
              L(1, chi) into 2 h(F) log(eps) / sqrt(Delta), where eps is the fundamental unit of
              norm +1 and h(F) the wide class number. Combining steps 1 and 2 yields the analytic
              Stark theorem over Q: L'(0, chi) = h(F) log(eps), for every real quadratic field
              whatsoever. The instance's h = 64 and log(eps) are plugged into a general theorem.
            </li>
            <li>
              <span className="text-slate-200">Stark unit (conjecture-level, general form).</span>{' '}
              The S-form identity L'_S(0, psi) = -(1/W) sum_g psi(g) log |g(u)|_w is discharged by
              the unit u = eps^(-h(F)): the trivial character contributes zero by the vanishing
              order of the S-truncated zeta, and every nontrivial character contributes exactly
              L'(0, chi). Over Q with one real place the unit group has rank one, so this closes
              the rank-1 abelian Stark conjecture; the same leading-coefficient-matching scheme
              is the template for higher-rank and general-base settings.
            </li>
            <li>
              <span className="text-slate-200">What the d = 2048 instance adds.</span>{' '}
              Kernel-certified arithmetic payload: the exhaustive census of 796 reduced forms in
              128 reduction cycles giving h = 64 with an injective form-to-class map and
              Minkowski bounds, the Kummer-Dedekind ideal counting through the monogenic
              generator, the Gauss sum sign tau = +sqrt(D) via CRT, and the 4^11 = 2048^2
              SIC-POVM orbit. Each of these engines (census, form-to-class injection, ideal
              counting, Gauss sum decomposition) is parameterized by the discriminant; the
              instance proves the general pipeline end-to-end with zero sorries.
            </li>
          </ol>
        </div>
        <div className="mt-3 flex flex-wrap gap-2">
          <a
            href={repo('yang-mills-lean4')}
            target="_blank"
            rel="noreferrer"
            className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded border border-amber-500/40 bg-amber-500/10 text-amber-200 hover:bg-amber-500/20 text-xs font-mono"
          >
            <span>yang-mills-lean4</span>
            <ExternalLink className="w-3 h-3" />
          </a>
          <a
            href={repo('p4rakernel')}
            target="_blank"
            rel="noreferrer"
            className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded border border-slate-700/80 bg-[#07090e] text-slate-300 hover:text-amber-200 hover:border-amber-500/40 text-xs font-mono"
          >
            <span>p4rakernel (kernel + p4ramill corpus)</span>
            <ExternalLink className="w-3 h-3" />
          </a>
        </div>
      </section>

      <section className="rounded border border-slate-800/80 bg-[#0b0e15]/70 p-5">
        <div className="flex items-center gap-2.5">
          <span className="w-7 h-7 rounded border border-cyan-500/40 bg-cyan-500/10 flex items-center justify-center text-cyan-300">
            <Compass className="w-3.5 h-3.5" />
          </span>
          <h2 className="text-base font-semibold text-slate-100">Conjecture programs in the corpus</h2>
        </div>
        <p className="mt-1.5 text-sm text-slate-400 max-w-3xl">
          The corpus holds over 5,300 Lean modules across the kernel, the p4ramill corpus, the
          organism runtime, and the Yang-Mills repository. Program material is spread by subject,
          not confined to labeled directories: use the search term under each card in the{' '}
          <span className="text-amber-200">Corpus</span> tab to pull up every indexed module of
          that family, with its theorems, definitions, and axiom footprint.
        </p>
      </section>

      <div className="grid gap-4 md:grid-cols-2">
        {PROGRAMS.map((p) => (
          <section
            key={p.name}
            className="rounded border border-slate-800/80 bg-[#0b0e15]/70 p-5 flex flex-col"
          >
            <div className="flex items-start justify-between gap-3">
              <h3 className="text-sm font-semibold text-slate-100">{p.name}</h3>
              <span className={`shrink-0 text-[11px] font-mono border rounded px-1.5 py-0.5 ${statusColor(p.statusTone)}`}>
                {p.status}
              </span>
            </div>
            <p className="mt-2.5 text-sm text-slate-400">{p.description}</p>
            <div className="mt-auto pt-3">
              <p className="text-[11px] font-mono text-slate-500">entry: {p.entry}</p>
              <p className="text-[11px] font-mono text-slate-500">
                corpus search: <span className="text-amber-200/80">{p.search}</span>
              </p>
            </div>
          </section>
        ))}
      </div>

      <section className="rounded border border-slate-800/80 bg-[#0b0e15]/70 p-5">
        <h2 className="text-base font-semibold text-slate-100">The stack</h2>
        <p className="mt-1.5 text-sm text-slate-400 max-w-3xl">
          Each collection below feeds the programs above, from the kernel carrier up through the
          executable corpus and the organism runtime.
        </p>
      </section>

      <div className="grid gap-4 md:grid-cols-2">
        {COLLECTIONS.map((c) => {
          const Icon = c.icon;
          return (
            <section
              key={c.name}
              className="rounded border border-slate-800/80 bg-[#0b0e15]/70 p-5 flex flex-col"
            >
              <div className="flex items-start justify-between gap-3">
                <div className="flex items-center gap-2.5">
                  <span className="w-8 h-8 rounded border border-amber-500/40 bg-amber-500/10 flex items-center justify-center text-amber-300">
                    <Icon className="w-4 h-4" />
                  </span>
                  <div>
                    <h3 className="text-sm font-semibold text-slate-100">{c.name}</h3>
                    <span className="text-[11px] font-mono text-slate-500">{c.tag}</span>
                  </div>
                </div>
                <a
                  href={repo(c.repoName)}
                  target="_blank"
                  rel="noreferrer"
                  aria-label={`${c.name} on GitHub`}
                  className="inline-flex items-center gap-1 px-2 py-1 rounded border border-slate-700/80 text-slate-400 hover:text-amber-200 hover:border-amber-500/40 text-[11px] font-mono transition-colors"
                >
                  <span>{c.repoName}</span>
                  <ExternalLink className="w-3 h-3" />
                </a>
              </div>
              <p className="mt-3 text-sm text-slate-400">{c.description}</p>
              <ul className="mt-3 space-y-1.5">
                {c.highlights.map((h) => (
                  <li key={h} className="flex gap-2 text-xs text-slate-300">
                    <span className="text-amber-400/80 mt-0.5">▸</span>
                    <span>{h}</span>
                  </li>
                ))}
              </ul>
            </section>
          );
        })}
      </div>

      <section className="rounded border border-slate-800/80 bg-[#0b0e15]/70 p-5">
        <h3 className="text-sm font-semibold text-slate-100">How to verify</h3>
        <ol className="mt-2 list-decimal list-inside space-y-1 text-sm text-slate-400">
          <li>
            Clone{' '}
            <a
              className="text-amber-200 hover:underline"
              href={repo('p4rakernel')}
              target="_blank"
              rel="noreferrer"
            >
              p4rakernel
            </a>{' '}
            and{' '}
            <a
              className="text-amber-200 hover:underline"
              href={repo('yang-mills-lean4')}
              target="_blank"
              rel="noreferrer"
            >
              yang-mills-lean4
            </a>
            , both with a pinned <code className="font-mono text-xs text-slate-300">lean-toolchain</code>.
          </li>
          <li>Build the kernel fork, then the p4ramill corpus with lake.</li>
          <li>
            Check the axiom audits in the repo READMEs, then run the Stark and BSD modules of
            interest: every declaration carries its own axiom footprint.
          </li>
        </ol>
      </section>
    </div>
  );
};
