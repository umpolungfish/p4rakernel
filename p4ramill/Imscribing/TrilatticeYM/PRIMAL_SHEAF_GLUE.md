# Paradox as the Primal Sheaf Glue

Formal counterpart of section 4 of `ig-docs/000_MANUSCRIPTS/re_entry_primal_sheaf_glue_spectral_criticality.tex` and of research item A.6 in that manuscript. Module: `Imscribing.TrilatticeYM.PrimalSheafGlue`. Build with `lake build Imscribing.TrilatticeYM.PrimalSheafGlue`.

## 1. Explicit finite sheaf

The site has four opens: `O` (overlap), `L` (truth neighbourhood), `R` (falsity neighbourhood), `X` (total). Inclusion is `O ⊆ L`, `O ⊆ R`, `L ⊆ X`, `R ⊆ X`. The cover of `X` is `{L, R}` with intersection `O`.

Sections:

| open | sections | reading |
| --- | --- | --- |
| `L` | `Bool` | truth support |
| `R` | `Bool` | falsity support |
| `O` | `Belnap4` | overlap datum |
| `X` | `Bool × Bool × Bool` | `(T, F, B)` bits, `N` fixed false |

Restrictions are `resLX (t,f,b) = t`, `resRX (t,f,b) = f`, `resOX (t,f,b) = B` iff `b`. The two arm restrictions are `resOL t = B` iff `t` and `resOR f = B` iff `f`. So a truth local and a falsity local both cross into the overlap as `B`.

Compatibility and gluing:

```
Compatible a b := resOL a = resOR b
IsGlue a b s := resLX s = a ∧ resRX s = b ∧ resOX s = resOL a ∧ resOX s = resOR b
```

## 2. Proved statements

All 18 theorems are discharged by finite computation or case analysis. Zero `sorry`.

- `compatible_iff_eq`: `Compatible a b ↔ a = b`. The mixed families `(true, false)` and `(false, true)` are incompatible.
- `sheaf_unique_glue`: every compatible pair has exactly one glued section.
- `truth_and_falsity_need_paradox`: `resOL true = B`, `resOR true = B`, and both mixed families fail compatibility.
- `mixed_locals_do_not_glue`: no section glues a mixed family.
- `paradox_family_has_overlap_B`: the family `(true, true)` is compatible and its overlap is exactly `B`.
- `paradox_global_section_unique`, `paradox_global_section_exists`, `paradox_global_section_folds_to_B`: the unique global section of that family is `(true, true, true)` and its fold `canonicalMu` is `B`.
- `paradox_global_section_is_glut`: `lift paradoxSection = δ(T) ⊔ δ(F) ⊔ δ(B)` in the information order.
- `overlap_lift_core_law`: `canonicalMu (canonicalDelta B) = B`.
- `overlap_lift_idempotent`, `overlap_lift_reentry_fixed`, `overlap_lift_reentry_stays_paradox`: `δ(B)` is fixed by `Inc` and `R`, and its fold stays `B`.
- `glued_section_stable_under_reentry`, `glued_section_below_walk`, `glued_section_below_totality`, `glut_below_glued_section`, `glued_section_is_not_void`: the glued section is a glut, is fixed by re-entry, advances monotonically under `canonicalWalk`, and remains below `sTopI`.

## 3. What this establishes

The paradox is not an extra datum attached to an already compatible family. It is the only overlap value that makes opposed truth and falsity locals compatible at all. This is the manuscript's claim that the glue helps generate compatibility, now a kernel-checked statement.

The residue and the glue are one object. `δ(B) = sBoth` is the canonical lift of the overlap into `SIXTEEN_3`, it is fixed by `Inc` and `R`, and `canonicalMu (δ(B)) = B`. The core law `μ ∘ δ = id` makes the split and re-integration of the overlap lossless. The global section produced by gluing is `δ(T) ⊔ δ(F) ⊔ δ(B)`, whose fold is again `B`. Re-entry produces the overlap, and the overlap licenses further re-entry without changing its fold.

Paraconsistency is structural here. The glued section carries truth support and falsity support together, does not collapse to the void, and is stable under re-entry. Its informational walk continues to `sTopI`, so coherence is approached by monotone gain rather than by contradiction collapse.

## 4. Frame reconstruction, criticality, and spectral residue are the same glue

The SIC dual reconstruction acts on `Belnap4` indexed probability coordinates with `Phi = (d+1)I - (1/d)J`, `d = 2`. `sic_uniform_contrast` proves `Phi = P0 + 3 P⊥`, `sic_uniform_fixed` proves gain 1 on the uniform sector, and `sic_contrast_gain` proves gain 3 on the contrast sector.

`paradox_overlap_opens_frame` and `void_overlap_closes_frame` tie the lower frame bound to the overlap: the paradox overlap `B` gives gain 3, the void overlap `N` gives gain 0. Frame criticality is the overlap switch of the primal sheaf glue.

`residue_cancels_iff_glue` proves that the leading spectral residue vanishes exactly on the compatible families. `paradox_residue_cancels` and `mixed_residue_survives` fix the two cases. `paradox_transfer_is_quadratic` gives transfer `ω^-2` for the paradox family, and `mixed_transfer_has_linear_tail` gives the retained `ω^-1` tail for a mixed family. `frame_gain_and_residue_share_overlap` proves that gain 3 and residue 0 occur on the same overlap `B`.

Reconstruction gain, frame bound, and transfer residue are the overlap datum of the primal sheaf glue under three readings, and each reading is a kernel-checked theorem in `PrimalSheafGlue`.

## 5. Sole input

The input type of the frame and residue constructions is `GlueInput = Belnap4`, the overlap section itself. `frameInput`, `residueInput`, and `transferInput` have no other argument.

`glue_constructions_factor` proves that for every compatible family, the gain `sicGain (resOL a)`, the residue `leadingResidue a b`, and the transfer `transfer a b ω` equal `frameInput`, `residueInput`, and `transferInput` evaluated at the family's single overlap datum `resOL a`. `mixed_families_have_no_common_overlap` proves that a mixed family supplies no such datum, since its two arm restrictions differ. `same_overlap_same_constructions` proves that equal overlap data give equal gain, residue, and transfer.

`paradox_is_unique_maximal_gain_input` proves that gain 3 selects exactly `B`. `zero_residue_inputs` proves that vanishing residue selects `B` and `N`, and `residue_input_off_axis` fixes the remaining two values at 1. The paradox overlap is the unique datum that gives both maximal frame gain and cancellation.
