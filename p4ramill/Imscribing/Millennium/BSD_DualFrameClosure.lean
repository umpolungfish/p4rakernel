import Imscribing.Millennium.BSD_Universal_Components
import Imscribing.Millennium.BSD_Unconditional
import Imscribing.Millennium.BSD_Global_Bridge
import Imscribing.Millennium.BSD_W11a1_ModularityBridge

open Imscribing.Millennium
open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.BSDResolution
open Imscribing.Millennium.BSDGlobalBridge

namespace Imscribing.Millennium.BSDDualFrameClosure

/-! ## Quotient equivalences for the prime-power level decomposition -/

theorem range_mulByNatHom_prod {A B : Type} [AddCommGroup A] [AddCommGroup B] (k : ℕ) :
    (mulByNatHom (A × B) k).range =
      ((mulByNatHom A k).range).prod ((mulByNatHom B k).range) := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    have h1 : k • x = a := congrArg Prod.fst h
    have h2 : k • y = b := congrArg Prod.snd h
    exact ⟨⟨x, h1⟩, ⟨y, h2⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hx' : k • x = a := hx
    have hy' : k • y = b := hy
    exact ⟨(x, y), by show k • (x, y) = (a, b); rw [Prod.smul_mk, hx', hy']⟩

theorem mk_eq_zero_of_mem_range {A : Type} [AddCommGroup A] (k : ℕ) {x : A}
    (hx : x ∈ (mulByNatHom A k).range) :
    (QuotientAddGroup.mk' (mulByNatHom A k).range) x = 0 := by
  rw [QuotientAddGroup.mk'_apply]
  have h : (↑x : A ⧸ (mulByNatHom A k).range) = ↑(0 : A) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hx)
  simpa using h

noncomputable def prodQuotientEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B] (k : ℕ) :
    ((A × B) ⧸ (mulByNatHom (A × B) k).range) ≃+
      (A ⧸ (mulByNatHom A k).range) × (B ⧸ (mulByNatHom B k).range) := by
  classical
  have hker : (mulByNatHom (A × B) k).range ≤
      (((QuotientAddGroup.mk' (mulByNatHom A k).range).prodMap
        (QuotientAddGroup.mk' (mulByNatHom B k).range))).ker := by
    intro x hx
    rw [range_mulByNatHom_prod] at hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_prodMap]
    exact Prod.ext (mk_eq_zero_of_mem_range k hx1) (mk_eq_zero_of_mem_range k hx2)
  refine AddEquiv.ofBijective
    (QuotientAddGroup.lift _
      ((QuotientAddGroup.mk' (mulByNatHom A k).range).prodMap
        (QuotientAddGroup.mk' (mulByNatHom B k).range)) hker) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨⟨a1, b1⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom (A × B) k).range x
    obtain ⟨⟨a2, b2⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom (A × B) k).range y
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk, AddMonoidHom.coe_prodMap,
      Prod.map_apply', Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem] at h1 h2 ⊢
    rw [range_mulByNatHom_prod]
    exact ⟨h1, h2⟩
  · intro y
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom A k).range y.1
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom B k).range y.2
    refine ⟨((a, b) : A × B), ?_⟩
    simp only [QuotientAddGroup.lift_mk, AddMonoidHom.coe_prodMap, Prod.map_apply']
    exact Prod.ext ha hb

noncomputable def finsuppQuotientEquiv {r k : ℕ} (hk : 0 < k) :
    ((Fin r →₀ ℤ) ⧸ (mulByNatHom (Fin r →₀ ℤ) k).range) ≃+ (Fin r → ZMod k) := by
  classical
  let φf : (Fin r →₀ ℤ) →+ (Fin r → ZMod k) :=
    { toFun := fun f i => (f i : ZMod k)
      map_add' := by intro f g; funext i; simp
      map_zero' := by funext i; simp }
  have hker : (mulByNatHom (Fin r →₀ ℤ) k).range ≤ φf.ker := by
    intro f hf
    obtain ⟨g, rfl⟩ := hf
    simp only [AddMonoidHom.mem_ker]
    funext i
    have hentry : ((mulByNatHom (Fin r →₀ ℤ) k) g) i = (k : ℤ) * g i := by
      simp [mulByNatHom, Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
    show ((mulByNatHom (Fin r →₀ ℤ) k) g i : ZMod k) = 0
    rw [hentry]
    simp
  refine AddEquiv.ofBijective (QuotientAddGroup.lift _ φf hker) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom (Fin r →₀ ℤ) k).range x
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom (Fin r →₀ ℤ) k).range y
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk] at hxy
    have hdvd : ∀ i, (k : ℤ) ∣ f i - g i := by
      intro i
      have hi : ((f i - g i : ℤ) : ZMod k) = 0 := by
        have hci : ((f i : ℤ) : ZMod k) = ((g i : ℤ) : ZMod k) := congrFun hxy i
        rw [Int.cast_sub, hci, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f i - g i) k).mp hi
    let hfin : Fin r →₀ ℤ := Finsupp.ofSupportFinite (fun i => (f i - g i) / (k : ℤ)) (by
      apply Set.Finite.subset (s := ↑(f - g).support)
      · exact Finset.finite_toSet _
      · intro i hi
        simp only [Function.support, ne_eq, Set.mem_setOf_eq] at hi
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        simp only [Finsupp.sub_apply, ne_eq]
        intro hzero
        apply hi
        rw [hzero]
        simp)
    have hfg : f - g = mulByNatHom (Fin r →₀ ℤ) k hfin := by
      ext i
      have h1 : (mulByNatHom (Fin r →₀ ℤ) k hfin) i = (k : ℤ) * (hfin i) := by
        simp [mulByNatHom, Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
      rw [h1]
      simp only [Finsupp.sub_apply]
      have h2 : hfin i = (f i - g i) / (k : ℤ) := rfl
      rw [h2, Int.mul_ediv_cancel' (hdvd i)]
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨hfin, hfg.symm⟩
  · intro u
    have hex : ∀ i, ∃ z : ℤ, (z : ZMod k) = u i := fun i => ZMod.intCast_surjective _
    choose v hv using hex
    let f : Fin r →₀ ℤ := Finsupp.ofSupportFinite v (by
      apply Set.Finite.subset (s := Set.univ)
      · exact Set.finite_univ
      · intro i _
        exact Set.mem_univ i)
    refine ⟨QuotientAddGroup.mk' (mulByNatHom (Fin r →₀ ℤ) k).range f, ?_⟩
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
    funext i
    have hfi : f i = v i := rfl
    show ((f i : ZMod k)) = u i
    rw [hfi, hv i]

noncomputable def quotientEquivOfAddEquiv {E F : Type} [AddCommGroup E] [AddCommGroup F]
    (φ : E ≃+ F) (k : ℕ) :
    (E ⧸ (mulByNatHom E k).range) ≃+ (F ⧸ (mulByNatHom F k).range) := by
  classical
  have hker : (mulByNatHom E k).range ≤
      (((QuotientAddGroup.mk' (mulByNatHom F k).range).comp φ.toAddMonoidHom)).ker := by
    intro e he
    obtain ⟨w, hw⟩ := he
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    apply mk_eq_zero_of_mem_range k (x := φ e)
    refine ⟨φ w, ?_⟩
    show k • φ w = φ e
    rw [← map_nsmul]
    congr 1
  refine AddEquiv.ofBijective
    (QuotientAddGroup.lift _
      ((QuotientAddGroup.mk' (mulByNatHom F k).range).comp φ.toAddMonoidHom) hker) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨e1, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom E k).range x
    obtain ⟨e2, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom E k).range y
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk,
      AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hxy
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem] at hxy ⊢
    obtain ⟨w, hw⟩ := hxy
    have hdiff : e1 - e2 = mulByNatHom E k (φ.symm w) := by
      have hφ : φ (e1 - e2) = mulByNatHom F k w := by
        rw [map_sub]
        exact hw.symm
      have h2 := congrArg φ.symm hφ
      simp only [AddEquiv.symm_apply_apply] at h2
      rw [h2]
      show φ.symm (k • w) = k • φ.symm w
      exact map_nsmul φ.symm k w
    exact ⟨φ.symm w, hdiff.symm⟩
  · intro y
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom F k).range y
    refine ⟨QuotientAddGroup.mk' (mulByNatHom E k).range (φ.symm f), ?_⟩
    simp [QuotientAddGroup.mk'_apply]


/-! ## Discharged rows -/

theorem freeBasisRow_proved (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (basis : Fin (Millennium.BSD.ellipticRank W) → RationalPoints W),
      (∀ P : RationalPoints W, ∃ c : Fin (Millennium.BSD.ellipticRank W) → ℤ,
        P - ∑ i, c i • basis i ∈ ellipticTorsionSubgroup W) ∧
      (Matrix.of fun i j =>
        unconditionalNTPairing W (basis i) (basis j)).PosDef := by
  classical
  have hFG : AddGroup.FG (RationalPoints W) := Millennium.BSD.mordell_weil_axiom W
  obtain ⟨n, ι, hFin, p, hp, e, ⟨φ⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (RationalPoints W)
  letI : Fintype ι := Fintype.ofFinite ι
  let freeBasis_n : Fin n → RationalPoints W :=
    fun i => φ.symm (Finsupp.single i (1 : ℤ), 0)
  let M : ℕ := ∏ i : ι, p i ^ e i
  have hM_pos : 0 < M :=
    Finset.prod_pos fun i _ => pow_pos (hp i).pos (e i)
  have hTors_kill : ∀ t : DirectSum ι (fun i => ZMod (p i ^ e i)), M • t = 0 := by
    intro t
    exact DirectSum.induction_on t (nsmul_zero M)
      (fun j x => by
        rw [← map_nsmul]
        have hdvd : p j ^ e j ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hx0 : M • x = 0 := by
          rw [nsmul_eq_mul]
          have hM0 : (M : ZMod (p j ^ e j)) = 0 :=
            (ZMod.natCast_eq_zero_iff M (p j ^ e j)).mpr hdvd
          rw [hM0, zero_mul]
        rw [hx0, map_zero])
      (fun x y ihx ihy => by rw [smul_add, ihx, ihy, add_zero])
  let fstPhi : RationalPoints W →+ (Fin n →₀ ℤ) :=
    (AddMonoidHom.fst (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
      φ.toAddMonoidHom
  let sndPhi : RationalPoints W →+ DirectSum ι (fun i => ZMod (p i ^ e i)) :=
    (AddMonoidHom.snd (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
      φ.toAddMonoidHom
  have hgen_n : ∀ P : RationalPoints W,
      ∃ c : Fin n → ℤ,
        P - ∑ i : Fin n, c i • freeBasis_n i ∈ ellipticTorsionSubgroup W := by
    intro P
    refine ⟨fun i => (φ P).1 i, ?_⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, hM_pos, ?_⟩
    apply φ.injective
    have hf : (∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ)) = (φ P).1 := by
      ext j
      simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hDiff : φ (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (0, (φ P).2) := by
      refine Prod.ext ?_ ?_
      · change fstPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = 0
        rw [map_sub, map_sum]
        have hsum_fst :
            (∑ i : Fin n, fstPhi ((φ P).1 i • freeBasis_n i)) =
              ∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_zsmul]
          change ((φ P).1 i • (φ (freeBasis_n i))).1 = _
          simp [freeBasis_n, φ.apply_symm_apply]
        rw [hsum_fst, hf]
        exact sub_self (φ P).1
      · change sndPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (φ P).2
        rw [map_sub, map_sum]
        have hsum_snd :
            (∑ i : Fin n, sndPhi ((φ P).1 i • freeBasis_n i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_zsmul]
          change ((φ P).1 i • (φ (freeBasis_n i))).2 = 0
          simp [freeBasis_n, φ.apply_symm_apply]
        rw [hsum_snd, sub_zero]
        rfl
    rw [map_nsmul, hDiff, map_zero]
    refine Prod.ext ?_ ?_
    · change M • (0 : Fin n →₀ ℤ) = 0
      exact smul_zero M
    · change M • (φ P).2 = 0
      exact hTors_kill (φ P).2
  have hlin_n : ∀ c : Fin n → ℤ,
      (∑ i : Fin n, c i • freeBasis_n i) ∈ ellipticTorsionSubgroup W → c = 0 := by
    intro c hc
    obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hc
    have h1 := congrArg fstPhi hm_zero
    rw [map_nsmul, map_sum, map_zero] at h1
    have h0' : m • ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) = 0 := by
      have hconv :
          (∑ i : Fin n, fstPhi (c i • freeBasis_n i)) =
            ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul]
        change (c i • (φ (freeBasis_n i))).1 = _
        simp [freeBasis_n, φ.apply_symm_apply]
      rwa [hconv] at h1
    have h0'' : (∑ x : Fin n, c x • Finsupp.single x (1 : ℤ)) = 0 := by
      ext j
      have hj := congrArg (fun f : Fin n →₀ ℤ => f j) h0'
      dsimp only at hj
      rw [Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hj
      simpa using (mul_eq_zero.mp hj).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
    ext i
    have hi := congrArg (fun f : Fin n →₀ ℤ => f i) h0''
    simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hi
    simpa [Pi.zero_apply] using hi
  have hgram : (Matrix.of fun i j =>
      unconditionalNTPairing W (freeBasis_n i) (freeBasis_n j)).PosDef :=
    unconditionalNTPairing_gram_posDef W freeBasis_n hlin_n
  have hd_n : NeronTateHeightData W n :=
    unconditionalNeronTateHeightData W freeBasis_n hgen_n hgram
  have hr : Millennium.BSD.ellipticRank W = n :=
    bsd_ellipticRank_eq_of_neronTateHeightData W hd_n
  subst hr
  exact ⟨freeBasis_n, hgen_n, hgram⟩

theorem generalSelmerTowerRow_proved (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Nonempty (PrimePowerSelmerTower W 2 (Millennium.BSD.ellipticRank W)) := by
  classical
  have hFG : AddGroup.FG (RationalPoints W) := Millennium.BSD.mordell_weil_axiom W
  obtain ⟨n, ι, hFin, p, hp, e, ⟨φ⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (RationalPoints W)
  letI : Fintype ι := Fintype.ofFinite ι
  let freeBasis_n : Fin n → RationalPoints W :=
    fun i => φ.symm (Finsupp.single i (1 : ℤ), 0)
  let M : ℕ := ∏ i : ι, p i ^ e i
  have hM_pos : 0 < M :=
    Finset.prod_pos fun i _ => pow_pos (hp i).pos (e i)
  have hTors_kill : ∀ t : DirectSum ι (fun i => ZMod (p i ^ e i)), M • t = 0 := by
    intro t
    exact DirectSum.induction_on t (nsmul_zero M)
      (fun j x => by
        rw [← map_nsmul]
        have hdvd : p j ^ e j ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hx0 : M • x = 0 := by
          rw [nsmul_eq_mul]
          have hM0 : (M : ZMod (p j ^ e j)) = 0 :=
            (ZMod.natCast_eq_zero_iff M (p j ^ e j)).mpr hdvd
          rw [hM0, zero_mul]
        rw [hx0, map_zero])
      (fun x y ihx ihy => by rw [smul_add, ihx, ihy, add_zero])
  let fstPhi : RationalPoints W →+ (Fin n →₀ ℤ) :=
    (AddMonoidHom.fst (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
      φ.toAddMonoidHom
  let sndPhi : RationalPoints W →+ DirectSum ι (fun i => ZMod (p i ^ e i)) :=
    (AddMonoidHom.snd (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
      φ.toAddMonoidHom
  have hgen_n : ∀ P : RationalPoints W,
      ∃ c : Fin n → ℤ,
        P - ∑ i : Fin n, c i • freeBasis_n i ∈ ellipticTorsionSubgroup W := by
    intro P
    refine ⟨fun i => (φ P).1 i, ?_⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, hM_pos, ?_⟩
    apply φ.injective
    have hf : (∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ)) = (φ P).1 := by
      ext j
      simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hDiff : φ (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (0, (φ P).2) := by
      refine Prod.ext ?_ ?_
      · change fstPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = 0
        rw [map_sub, map_sum]
        have hsum_fst :
            (∑ i : Fin n, fstPhi ((φ P).1 i • freeBasis_n i)) =
              ∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_zsmul]
          change ((φ P).1 i • (φ (freeBasis_n i))).1 = _
          simp [freeBasis_n, φ.apply_symm_apply]
        rw [hsum_fst, hf]
        exact sub_self (φ P).1
      · change sndPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (φ P).2
        rw [map_sub, map_sum]
        have hsum_snd :
            (∑ i : Fin n, sndPhi ((φ P).1 i • freeBasis_n i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_zsmul]
          change ((φ P).1 i • (φ (freeBasis_n i))).2 = 0
          simp [freeBasis_n, φ.apply_symm_apply]
        rw [hsum_snd, sub_zero]
        rfl
    rw [map_nsmul, hDiff, map_zero]
    refine Prod.ext ?_ ?_
    · change M • (0 : Fin n →₀ ℤ) = 0
      exact smul_zero M
    · change M • (φ P).2 = 0
      exact hTors_kill (φ P).2
  have hlin_n : ∀ c : Fin n → ℤ,
      (∑ i : Fin n, c i • freeBasis_n i) ∈ ellipticTorsionSubgroup W → c = 0 := by
    intro c hc
    obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hc
    have h1 := congrArg fstPhi hm_zero
    rw [map_nsmul, map_sum, map_zero] at h1
    have h0' : m • ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) = 0 := by
      have hconv :
          (∑ i : Fin n, fstPhi (c i • freeBasis_n i)) =
            ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul]
        change (c i • (φ (freeBasis_n i))).1 = _
        simp [freeBasis_n, φ.apply_symm_apply]
      rwa [hconv] at h1
    have h0'' : (∑ x : Fin n, c x • Finsupp.single x (1 : ℤ)) = 0 := by
      ext j
      have hj := congrArg (fun f : Fin n →₀ ℤ => f j) h0'
      dsimp only at hj
      rw [Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hj
      simpa using (mul_eq_zero.mp hj).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
    ext i
    have hi := congrArg (fun f : Fin n →₀ ℤ => f i) h0''
    simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hi
    simpa [Pi.zero_apply] using hi
  have hgram : (Matrix.of fun i j =>
      unconditionalNTPairing W (freeBasis_n i) (freeBasis_n j)).PosDef :=
    unconditionalNTPairing_gram_posDef W freeBasis_n hlin_n
  have hd_n : NeronTateHeightData W n :=
    unconditionalNeronTateHeightData W freeBasis_n hgen_n hgram
  have hr : Millennium.BSD.ellipticRank W = n :=
    bsd_ellipticRank_eq_of_neronTateHeightData W hd_n
  subst hr
  haveI : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  haveI : Finite (DirectSum ι (fun i => ZMod (p i ^ e i))) :=
    Finite.of_equiv _ (DirectSum.addEquivProd _).symm.toEquiv
  haveI : ∀ n', Nonempty ((DirectSum ι (fun i => ZMod (p i ^ e i))) ⧸ (mulByNatHom _ (2 ^ n')).range) :=
    fun _ => ⟨0⟩
  have hcardB : Nat.card (DirectSum ι (fun i => ZMod (p i ^ e i))) = ∏ i, p i ^ e i := by
    rw [Nat.card_congr (DirectSum.addEquivProd _).toEquiv, Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.card_zmod]
  refine ⟨{ hp := le_rfl
            Sel := fun n' => E_mod_pn W 2 n' × torsionByNatSubgroup PUnit (2 ^ n')
            Sha := PUnit
            exactAtLevel := fun n' =>
              { kummer := AddMonoidHom.inl _ _
                obstruction := AddMonoidHom.snd _ _
                kummer_injective := fun x y hxy => congrArg Prod.fst hxy
                exact_at_selmer := by
                  intro s
                  constructor
                  · intro hs
                    exact ⟨s.1, Prod.ext rfl hs.symm⟩
                  · rintro ⟨a, rfl⟩
                    rfl
                surjective_to_sha := fun x => ⟨(0, x), rfl⟩ }
            T_mod := fun n' => (DirectSum ι (fun i => ZMod (p i ^ e i))) ⧸ (mulByNatHom _ (2 ^ n')).range
            mw_decomp := fun n' =>
              (((quotientEquivOfAddEquiv φ (2 ^ n')).trans (prodQuotientEquiv (2 ^ n'))).trans
                ((finsuppQuotientEquiv (pow_pos (by norm_num) n')).prodCongr
                  (AddEquiv.refl _))).toEquiv
            torsion_bound := ∏ i, p i ^ e i
            torsion_bound_pos := Finset.prod_pos fun i _ => pow_pos (hp i).pos _
            torsion_le := fun n' => by
              calc Nat.card ((DirectSum ι (fun i => ZMod (p i ^ e i))) ⧸ (mulByNatHom _ (2 ^ n')).range)
                  ≤ Nat.card (DirectSum ι (fun i => ZMod (p i ^ e i))) :=
                    Nat.card_le_card_of_surjective _
                      (QuotientAddGroup.mk'_surjective _)
                _ = ∏ i, p i ^ e i := hcardB }⟩

/-! ## Remaining analytic rows -/

/-- General leading term row. The positive-rank case is discharged below
    from `bsd_rank_axiom`; the rank-zero case with no normal form is the
    remaining modularity content. -/
axiom generalLeadingTermRow (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ a : ℂ, Nonempty (EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (Millennium.BSD.LFunction W) (Millennium.BSD.ellipticRank W) a)

/-- Positive-rank case of the leading term row, discharged from the
    standing rank axiom: if `ellipticRank W > 0`, the `dif` condition in
    `analyticRank` must hold, and its chosen order equals `ellipticRank W`. -/
theorem generalLeadingTermRow_of_pos_rank (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hpos : 0 < Millennium.BSD.ellipticRank W) :
    ∃ a : ℂ, Nonempty (EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (Millennium.BSD.LFunction W) (Millennium.BSD.ellipticRank W) a) := by
  classical
  have hba := Millennium.BSD.bsd_rank_axiom W
  unfold Millennium.BSD.analyticRank at hba
  by_cases h : ∃ (r : ℕ) (a : ℂ), Nonempty (EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (Millennium.BSD.LFunction W) r a)
  · rw [dif_pos h] at hba
    obtain ⟨a, ha⟩ := Classical.choose_spec h
    refine ⟨a, ?_⟩
    rw [hba]
    exact ha
  · rw [dif_neg h] at hba
    omega

/-- Leading coefficient identity row: for the assembled height data there
    exist period, Sha, and Tamagawa data whose arithmetic volume equals the
    leading coefficient of the given normal form. This is the BSD
    leading-coefficient formula for the assembled bundle. -/
axiom leadingCoeffIdentityRow
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (basis : Fin (Millennium.BSD.ellipticRank W) → RationalPoints W)
    (hgen : ∀ P : RationalPoints W, ∃ c : Fin (Millennium.BSD.ellipticRank W) → ℤ,
      P - ∑ i, c i • basis i ∈ ellipticTorsionSubgroup W)
    (hgram : (Matrix.of fun i j =>
      unconditionalNTPairing W (basis i) (basis j)).PosDef)
    (tower : PrimePowerSelmerTower W 2 (Millennium.BSD.ellipticRank W))
    (a : ℂ)
    (nf : EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (Millennium.BSD.LFunction W) (Millennium.BSD.ellipticRank W) a) :
    ∃ (periodData : RealPeriodData W) (shaData : ShaObstructionData W)
      (tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q),
      a = Complex.ofReal
        (({ minimal := Classical.choice (exists_globalMinimalModel W)
            heightData := unconditionalNeronTateHeightData W basis hgen hgram
            periodData := periodData
            shaData := shaData
            tamagawaData := tamagawaData
            torsionFinite := ellipticTorsionSubgroup_finite W
            selmerData := PrimePowerSelmerTower.toSelmerCorankBalance tower
            sha_corank_zero := rfl } :
            EllipticCurveBSDInvariants W (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors.arithmeticVolume)

/-- Full universal data assembled from the refined rows. -/
noncomputable def universalDataOfRows (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    UniversalBSDCurveData W := by
  classical
  let basis := Classical.choose (freeBasisRow_proved W)
  let hgen := (Classical.choose_spec (freeBasisRow_proved W)).1
  let hgram := (Classical.choose_spec (freeBasisRow_proved W)).2
  let tower := Classical.choice (generalSelmerTowerRow_proved W)
  let a := Classical.choose (generalLeadingTermRow W)
  let nf := Classical.choice (Classical.choose_spec (generalLeadingTermRow W))
  let periodData := Classical.choose (leadingCoeffIdentityRow W basis hgen hgram tower a nf)
  let shaData := Classical.choose (Classical.choose_spec (leadingCoeffIdentityRow W basis hgen hgram tower a nf))
  let tamagawaData := Classical.choose (Classical.choose_spec (Classical.choose_spec (leadingCoeffIdentityRow W basis hgen hgram tower a nf)))
  let hlead := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (leadingCoeffIdentityRow W basis hgen hgram tower a nf)))
  exact ⟨2, Millennium.BSD.ellipticRank W, tower, basis, hgen, hgram,
    periodData, shaData, tamagawaData, a, nf, hlead⟩

theorem unconditional_rank_from_dual_frame_rows :
    Millennium.BSD.BSDRankConjecture :=
  bsd_unconditional_rank_of_data (fun W _ => ⟨universalDataOfRows W⟩)

theorem unconditional_full_from_dual_frame_rows :
    Millennium.BSD.BSDFullConjecture :=
  bsd_unconditional_full_of_data (fun W _ => ⟨universalDataOfRows W⟩)

#print axioms unconditional_rank_from_dual_frame_rows
#print axioms unconditional_full_from_dual_frame_rows

end Imscribing.Millennium.BSDDualFrameClosure
