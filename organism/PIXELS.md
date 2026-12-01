# The Visual Organism — `pixels.py`

A pixel-level viewer for the dialetheic organism. Everything drawn here is
either the organism's own recorded computation (replay, live, evolve, feed,
nlife) or a standalone trilattice cellular automaton that shares its state
carrier (life). Run everything through the CLI wrapper:

```sh
organism pixels <mode> [args]     # from the p4rakernel workspace root
```

---

## 1. What the organism is

The organism is a native C++ "resident body" (`src/kernel/inclosure.h` and
friends) whose cells carry values of the trilattice
**SIXTEEN_3 = P({N, T, F, B})** — the powerset of the four Belnap values:

| value | meaning |
|-------|---------|
| N | neither true nor false |
| T | true only |
| F | false only |
| B | both true and false |

Every cell is a four-bit membership mask with weights **N=1, T=2, F=4, B=8**;
one cell can hold any subset, so a colony cell may be e.g. {T,B} = mask 10.
The kernel's canonical transport to the VGI learner's alphabet
(`T,F,t,f`) is `N↦f, T↦t, F↦F, B↦T` — kernel falsity *is* VGI
constructivity — and the viewer colors the four generators directly:
N = blue, T = green, F = red, B = yellow.

A growth run (`organism grow`) advances a body of compartments connected by
birth: every new compartment records its **parent**, and the set of live
compartments, their states, the judge/generator programs, the clock and the
VGI learner (23,725 parameters) are all written to a JSON receipt:

```
p4rakernel/measurements/organism_cli/runs/<id>/return.json
```

One receipt = one complete observation of the organism acting.

---

## 2. What we are observing

Three verified structural facts drive the whole visualization:

1. **Every birth extends the compartment that is currently acting.**
   In the reference receipt, all 72 newborns have `parent == acting tip`,
   across 12 distinct tips. The body therefore literally *crawls*: growth
   happens at whichever pseudopod is executing.
2. **The clock is a membrane.** Each compartment carries 64 FDE clock cells;
   rendered as a ring around the body, it beats with the run's rhythm.
3. **Program revisions are body events.** A *generator* revision clears the
   local environment (a **molt**: the sea around the acting tip is wiped and
   regrown), a *judge* revision sends a **ripple** through the colony, and
   program revisions are routine.

Around the body sits a **sea** — a SIXTEEN_3 cellular automaton — so the
organism is shown living in the same state space it computes in.

---

## 3. The two Life laws on SIXTEEN_3

The sea obeys one of two rules, both applied independently to the four
membership rails of every cell (Moore neighborhood, synchronous update):

### Conway lift (`--rule conway`)

B3/S23 per rail: a rail is born on exactly 3 neighbors, survives on 2 or 3.
Restricting all cells to {∅, {T}} reproduces ordinary Life *exactly* — a
glider in the T rail is Conway's glider. Composite states emerge when rails
overlap: {T,F} interfaces pin, B-regions eat T- and F-regions on contact.

### Monotone bootstrap (`--rule monotone`, the kernel-named rule)

Retention plus bootstrap, in the canonical kernel naming:

```
B ← B ∨ #B≥2 ∨ #T≥2      T ← T ∨ #T≥2
F ← F ∨ #F≥2 ∨ #N≥2      N ← N ∨ #N≥2
```

Every clause is monotone in the information order `≤i = ⊆`, and retention
makes `Φ(C) ≥ C`, so the trajectory is an increasing chain in the complete
lattice. By Kleene/Tarski it terminates at the **least fixed point above the
seed** within 4·|G| steps. Along the way the three orders of the trilattice
pull apart: information strictly rises while truth (`≤t`) and falsity
(`≤f`) fall — the more the sea knows, the more both-true-and-false it
becomes. Observed regimes: **avalanche** from a B-cluster seed, **phase
separation** with pinned T/F interfaces, and **B-dominance** (B is a
predator of T and F). The LFP is the executable face of the Y-combinator
fixed-point containment audited in the kernel.

`--selftest` checks the worked example ({T,F} with counts N3 T2 F1 B3 →
{N,T,B}), glider conservation and translation, chain monotonicity, and the
bcluster LFP bound.

---

## 4. Modes

### `evolve` — the amoeba (the main event)

```sh
organism pixels evolve            # idles forever; Ctrl-C leaves
organism pixels evolve --grow 8   # grows its own next run when done
```

Replays the latest growth receipt as a crawling body: compartments revealed
in birth order at their birth positions, wake-trail behind the acting tips,
clock membrane, molts and ripples as events land. The sea runs Conway
gliders (`--sea-gliders 8`); body-B cells emit a **predator halo** that
converts adjacent sea cells to B, so the organism visibly eats its
environment. When the receipt's actions run out the amoeba goes idle — the
sea keeps drifting while it watches for a newer or longer run — and the
status line reminds you it is hungry.

### `feed <N>` — feeding the amoeba a number to factor

```sh
organism pixels feed 229246942561596014115497202574310411479
```

The screen is up immediately: a random sea (seeded from N) drifts while the
**digesting** status counts the seconds. Underneath, the native
source-braid factoring task runs (odd N ≥ 128 bits; 60 s budget by default).
When the receipt lands, the meal is animated from the organism's own
operations: N's source word is the **belt of pellets** along the bottom,
each operation is one **bite** — the candidate factor's Belnap bit-word
travels from the belt to the acting tip, and `eliminated` non-factors are
spat out — and `exact_product` is the **swallow**: the belt collapses into
the body and `p × q` is printed. Budget exhaustion prints the factor cursor
and "still hungry". A refused meal (runner error) is reported on exit.

### `nlife` — the organism's native Life, replayed

```sh
organism life --pattern pattern.txt --steps 12 --generations 12 --boundary toroidal
organism pixels nlife
```

`organism life` runs the kernel's own synchronous SIXTEEN_3 Life task
(`src/kernel/organism_life.h`, schema `sixteen3-life-v1`): one organism
growth step advances exactly one generation, the full board is retained,
and the VGI learner receives every generation as source and learning
context. Patterns are hex grids — one hex digit per cell (`0`=∅, `2`={T},
`b`={N,T,B}; `.` and `#` aliases), boundary `dead` or `toroidal`.
`nlife` replays every retained snapshot generation by generation with birth/
death counts on the status line — the viewer only paints what the organism
itself computed. The reference blinker (`000/222/000` on a 3×3 torus)
flashes once, saturates the torus, and correctly dies out.

### `life` — the standalone trilattice automaton

```sh
organism pixels life --seed bcluster --rule monotone   # watch the LFP form
organism pixels life --seed glider  --rule conway      # Conway, lifted
organism pixels life --seed organism                   # seeded from a real run
```

Seeds: `bcluster` (avalanche), `phases` (T/F interface pinning),
`upgrade` (constructive wave over a T-sea), `glider`, `random`,
`organism` (colonies from the latest receipt). Runs to the Tarski LFP
(monotone) or until `--steps`.

### `replay` / `live` / `grow` — the colony view

```sh
organism pixels replay [return.json] [--detail]   # icicle body + instrument panel
organism pixels live                              # tails the runs directory
organism pixels grow --steps 8                    # grow then replay
```

`replay` draws the colony as an icicle of compartments with the clock
membrane ring and tip wake; `--detail` swaps in the instrument panel (clock
cells, optimizer clock, frontier, rule predictions). `live` animates new
runs as they land.

---

## 5. Rendering

All modes render 24-bit-color half-block cells (two pixel-rows per terminal
row) through a persistent double-buffered screen: the first frame paints
fully, every later frame rewrites **only the cells that changed**. Nothing
ever clears the screen mid-animation, so there is no full-frame strobe —
pixels flicker only where something is actually happening.

---

## 6. Claims worth re-deriving by eye

- births land on the acting tip (watch `evolve`'s status line: `tip` changes,
  the new compartment appears at that tip's head);
- generator revisions molt the sea around the acting tip;
- the monotone sea only ever grows (`pops` on the `life` status line never
  decreases) and freezes at its LFP;
- the Conway sea is exact Life on {∅,{T}} — a lone T-glider is Conway's;
- B eats T and F, T/F interfaces pin, constructivity propagates as a
  secondary wave ahead of truth.
