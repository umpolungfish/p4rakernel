namespace CodexFibonacci

/-! 1. Belnap FOUR & Split–Fuse Retraction (`μ ∘ δ = id`) -/

inductive V where
  | N | T | F | B
  deriving DecidableEq, Repr

def V.fromEvidence : Bool → Bool → V
  | false, false => .N
  | true,  false => .T
  | false, true  => .F
  | true,  true  => .B

def V.bits : V → Bool × Bool
  | .N => (false, false)
  | .T => (true,  false)
  | .F => (false, true)
  | .B => (true,  true)

def V.join (a b : V) : V :=
  let (s1, r1) := a.bits
  let (s2, r2) := b.bits
  V.fromEvidence (s1 || s2) (r1 || r2)

def V.meet (a b : V) : V :=
  let (s1, r1) := a.bits
  let (s2, r2) := b.bits
  V.fromEvidence (s1 && s2) (r1 && r2)

def V.neg (a : V) : V :=
  let (s, r) := a.bits
  V.fromEvidence r s

def fsplit (v : V) : V × V := (v, v)
def ffuse (a b : V) : V := a.join b

theorem join_idem (a : V) : a.join a = a := by cases a <;> rfl
theorem join_comm (a b : V) : a.join b = b.join a := by cases a <;> cases b <;> rfl
theorem join_assoc (a b c : V) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem neg_involutive (a : V) : a.neg.neg = a := by cases a <;> rfl
theorem contradiction_non_explosion :
    V.T.join V.F = V.B ∧ V.B ≠ V.T ∧ V.B ≠ V.F := by decide

theorem special_split_fuse_four (v : V) :
    let (a, b) := fsplit v
    ffuse a b = v := by
  cases v <;> rfl

/-! 2. Section X: Numeric Thresholding Never Fabricates `B` (`eps < reject`) -/

def classifyScalar (x : Option Int) (eps reject : Int) : V :=
  match x with
  | none => .N
  | some v =>
      V.fromEvidence
        (match Int.decLe v eps with | isTrue _ => true | isFalse _ => false)
        (match Int.decLe reject v with | isTrue _ => true | isFalse _ => false)

theorem classifyScalar_ne_B (x : Option Int) {eps reject : Int} (h : eps < reject) :
    classifyScalar x eps reject ≠ .B := by
  cases x with
  | none => decide
  | some v =>
      simp only [classifyScalar]
      match Int.decLe v eps, Int.decLe reject v with
      | isTrue _, isTrue _ => omega
      | isTrue _, isFalse _ => decide
      | isFalse _, isTrue _ => decide
      | isFalse _, isFalse _ => decide

theorem classifyScalar_middle_band {v eps reject : Int} (h1 : eps < v) (h2 : v < reject) :
    classifyScalar (some v) eps reject = .N := by
  simp only [classifyScalar]
  match Int.decLe v eps, Int.decLe reject v with
  | isTrue _, _ => omega
  | _, isTrue _ => omega
  | isFalse _, isFalse _ => rfl

/-! 3. Section XI: `FOUR × FOUR` CNOT / Mixed-Signature Residual & Crowley Class -/

structure CnotResidual where
  comp : V
  leak : V
  deriving DecidableEq, Repr

inductive Tier where
  | Terminal | UnresolvedLeak | Crowley | Contaminated
  | InconsistentGate | Failed | Unmeasured
  deriving DecidableEq, Repr

def CnotResidual.tier (r : CnotResidual) : Tier :=
  match r.comp, r.leak with
  | .T, .T => .Terminal
  | .T, .N => .UnresolvedLeak
  | .T, .B => .Crowley
  | .T, .F => .Contaminated
  | .B, _  => .InconsistentGate
  | .F, _  => .Failed
  | .N, _  => .Unmeasured

def CnotResidual.compose (a b : CnotResidual) : CnotResidual :=
  ⟨a.comp.join b.comp, a.leak.join b.leak⟩

def CnotResidual.fuse (a b : CnotResidual) : CnotResidual := a.compose b
def CnotResidual.split (r : CnotResidual) : CnotResidual × CnotResidual := (r, r)

theorem residual_special_closed (r : CnotResidual) :
    let (a, b) := r.split
    CnotResidual.fuse a b = r := by
  cases r with | mk c l => cases c <;> cases l <;> rfl

theorem crowley_from_conflicting_arms :
    (CnotResidual.fuse ⟨.T, .T⟩ ⟨.T, .F⟩).tier = .Crowley := rfl

/-! 4. Sections IV & VI: IMASM 12-Op Protocols & Ouroboricity Crystal Addresses -/

inductive ImasmOp where
  | VINIT | TANCH | AFWD | AREV | CLINK | IMSCRIB
  | FSPLIT | FFUSE | EVALT | EVALF | ENGAGR | IFIX
  deriving DecidableEq, Repr

def allOps : List ImasmOp :=
  [ .VINIT, .TANCH, .AFWD, .AREV, .CLINK, .IMSCRIB,
    .FSPLIT, .FFUSE, .EVALT, .EVALF, .ENGAGR, .IFIX ]

def semiprimeProtocol : List ImasmOp :=
  [ .VINIT, .EVALT, .FSPLIT, .IMSCRIB, .EVALF, .ENGAGR,
    .FFUSE, .AFWD, .CLINK, .AREV, .IFIX, .TANCH ]

def primeProtocol : List ImasmOp :=
  [ .VINIT, .EVALT, .FSPLIT, .IMSCRIB, .AFWD, .CLINK,
    .EVALF, .AREV, .FFUSE, .ENGAGR, .IFIX, .TANCH ]

def isBoundedSplitFuse : List ImasmOp → Bool
  | .VINIT :: rest => checkSplit rest false
  | _ => false
where
  checkSplit : List ImasmOp → Bool → Bool
    | [], _ => false
    | [.TANCH], seenFuse => seenFuse
    | .FSPLIT :: rest, false => checkFuse rest
    | _ :: rest, seenFuse => checkSplit rest seenFuse
  checkFuse : List ImasmOp → Bool
    | [] => false
    | [.TANCH] => false
    | .FFUSE :: rest => checkSplit rest true
    | _ :: rest => checkFuse rest

def isComplete12 (p : List ImasmOp) : Bool :=
  p.length == 12 && allOps.all (fun op => p.contains op)

theorem protocols_valid :
    isComplete12 semiprimeProtocol = true ∧
    isComplete12 primeProtocol = true ∧
    isBoundedSplitFuse semiprimeProtocol = true ∧
    isBoundedSplitFuse primeProtocol = true := by
  decide

def codexStrides : List Nat := [4320000, 864000, 216000, 43200, 14400, 2880, 960, 240, 48, 12, 4, 1]

def encodeCoords : List Nat → List Nat → Nat
  | c :: cs, s :: ss => c * s + encodeCoords cs ss
  | _, _ => 0

theorem codex_tier_addresses :
    encodeCoords [3, 4, 3, 4, 2, 2, 2, 2, 1, 3, 2, 2] codexStrides = 17273854 ∧
    encodeCoords [0, 2, 3, 2, 2, 2, 1, 2, 1, 2, 2, 2] codexStrides = 2498482 ∧
    encodeCoords [2, 1, 2, 2, 0, 3, 1, 2, 2, 1, 2, 0] codexStrides = 10032596 ∧
    encodeCoords [1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0] codexStrides = 4331760 := rfl

end CodexFibonacci