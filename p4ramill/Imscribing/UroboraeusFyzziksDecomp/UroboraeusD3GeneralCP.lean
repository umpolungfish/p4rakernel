import Imscribing.UroboraeusFyzziksDecomp.UroboraeusD3BreakingCoordinates

/-!
# Uroboraeus: general D₃-coordinate CP polynomial for two family mass operators

Every complex 3 x 3 family matrix is represented by two D₃-invariant core
coordinates and the seven irreducible D₃-breaking coordinates from
`UroboraeusD3BreakingCoordinates`.  For a pair of matrices, the commutator
splits into the three terms

  [core₁, breaking₂] + [breaking₁, core₂] + [breaking₁, breaking₂],

because the two D₃-invariant cores commute.  The cubic trace of this sum is
the general degree-six CP polynomial in the two sets of coordinates.

The module also proves a stronger degeneracy obstruction: if either mass
operator is D₃-invariant, its commutator-cube trace with every partner is
zero.  The native one-parameter CP witness is recovered by specializing the
general coordinate polynomial to the already constructed native matrices.
-/

namespace Uroboraeus
namespace Physics
namespace D3GeneralCP

open Matrix
open D3BreakingCoordinates
open D3InvariantMasses
open NativeCPMixing

abbrev FamilyIndex := Fin 3
abbrev FamilyMatrix := Matrix FamilyIndex FamilyIndex ℂ

/-- Complete coordinates of a complex family matrix: the two invariant
coordinates and its seven irreducible D₃-breaking coordinates. -/
structure D3MassCoordinates where
  invariantDiagonal : ℂ
  invariantOffDiagonal : ℂ
  breaking : D3BreakingCoordinates

/-- The invariant core belonging to a coordinate tuple. -/
def d3CoordinatesCorePart (c : D3MassCoordinates) : FamilyMatrix :=
  d3InvariantNormalForm c.invariantDiagonal c.invariantOffDiagonal

/-- The irreducibly reconstructed D₃-breaking part. -/
def d3CoordinatesBreakingPart (c : D3MassCoordinates) : FamilyMatrix :=
  d3BreakingMatrixOfCoordinates c.breaking

/-- Reconstruct the full family matrix from all nine complex coordinates. -/
def d3MassMatrixOfCoordinates (c : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinatesCorePart c + d3CoordinatesBreakingPart c

/-- Extract all nine coordinates from a family matrix. -/
def d3MassCoordinatesOf (A : FamilyMatrix) : D3MassCoordinates where
  invariantDiagonal := d3AverageDiagonal A
  invariantOffDiagonal := d3AverageOffDiagonal A
  breaking := d3BreakingCoordinatesOf A

/-- The two invariant coordinates and seven breaking coordinates reconstruct
every complex 3 x 3 family matrix exactly. -/
theorem d3MassMatrixOfCoordinates_d3MassCoordinatesOf (A : FamilyMatrix) :
    d3MassMatrixOfCoordinates (d3MassCoordinatesOf A) = A := by
  change d3InvariantNormalForm (d3AverageDiagonal A)
      (d3AverageOffDiagonal A) +
      d3BreakingMatrixOfCoordinates (d3BreakingCoordinatesOf A) = A
  rw [← d3InvariantAverage_eq_normalForm A]
  exact (d3BreakingCoordinates_decomposition A).symm

/-- The first coordinate commutator: invariant core of the first mass
operator against the breaking part of the second. -/
def d3CoordinateCoreBreaking (x y : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinatesCorePart x * d3CoordinatesBreakingPart y -
    d3CoordinatesBreakingPart y * d3CoordinatesCorePart x

/-- The second coordinate commutator: breaking part of the first mass
operator against the invariant core of the second. -/
def d3CoordinateBreakingCore (x y : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinatesBreakingPart x * d3CoordinatesCorePart y -
    d3CoordinatesCorePart y * d3CoordinatesBreakingPart x

/-- The third coordinate commutator: interaction of the two D₃-breaking
remainders. -/
def d3CoordinateBreakingBreaking (x y : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinatesBreakingPart x * d3CoordinatesBreakingPart y -
    d3CoordinatesBreakingPart y * d3CoordinatesBreakingPart x

/-- The full commutator expressed in the three coordinate-level interaction
components. -/
def d3CoordinateCommutatorComponents (x y : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinateCoreBreaking x y +
    d3CoordinateBreakingCore x y +
    d3CoordinateBreakingBreaking x y

/-- The exact commutator decomposition in irreducible D₃ coordinates.  There
is no core-core term because the invariant core algebra is commutative. -/
theorem d3MassCommutator_eq_coordinateComponents
    (x y : D3MassCoordinates) :
    d3MassMatrixOfCoordinates x * d3MassMatrixOfCoordinates y -
      d3MassMatrixOfCoordinates y * d3MassMatrixOfCoordinates x =
    d3CoordinateCommutatorComponents x y := by
  unfold d3MassMatrixOfCoordinates d3CoordinateCommutatorComponents
    d3CoordinateCoreBreaking d3CoordinateBreakingCore
    d3CoordinateBreakingBreaking
  rw [D3InvariantMasses.commutator_add_add]
  rw [d3InvariantNormalForm_mul_comm]
  simp
  abel

/-- General two-mass CP polynomial in the full D₃ coordinate data.  Each
coordinate matrix is affine-linear in its two core scalars and seven
irreducible breaking coordinates; the commutator is bilinear and this cubic
trace is therefore a degree-six polynomial in the pair of coordinate tuples. -/
def d3CoordinateCPPolynomial (x y : D3MassCoordinates) : ℂ :=
  let K := d3CoordinateCommutatorComponents x y
  Matrix.trace (K * K * K)

/-- The coordinate polynomial is exactly the cubic trace of the commutator of
the reconstructed mass operators. -/
theorem d3CoordinateCPPolynomial_eq_massCommutatorTrace
    (x y : D3MassCoordinates) :
    d3CoordinateCPPolynomial x y =
      Matrix.trace
        ((d3MassMatrixOfCoordinates x * d3MassMatrixOfCoordinates y -
          d3MassMatrixOfCoordinates y * d3MassMatrixOfCoordinates x) *
         (d3MassMatrixOfCoordinates x * d3MassMatrixOfCoordinates y -
          d3MassMatrixOfCoordinates y * d3MassMatrixOfCoordinates x) *
         (d3MassMatrixOfCoordinates x * d3MassMatrixOfCoordinates y -
          d3MassMatrixOfCoordinates y * d3MassMatrixOfCoordinates x)) := by
  rw [d3MassCommutator_eq_coordinateComponents]
  rfl

/-- The coordinate polynomial is displayed as the cubic contraction of its
three bilinear interaction components. -/
theorem d3CoordinateCPPolynomial_eq_three_component_contraction
    (x y : D3MassCoordinates) :
    d3CoordinateCPPolynomial x y =
      Matrix.trace
        ((d3CoordinateCoreBreaking x y +
          d3CoordinateBreakingCore x y +
          d3CoordinateBreakingBreaking x y) *
         (d3CoordinateCoreBreaking x y +
          d3CoordinateBreakingCore x y +
          d3CoordinateBreakingBreaking x y) *
         (d3CoordinateCoreBreaking x y +
          d3CoordinateBreakingCore x y +
          d3CoordinateBreakingBreaking x y)) := rfl

/-! ### The D₃-degeneracy obstruction -/

/-- A D₃-invariant normal form has a repeated eigenspace: its commutator-cube
trace with any complex family matrix vanishes.  This is purely algebraic and
does not require Hermiticity of the partner. -/
theorem d3InvariantNormalForm_commutatorCubeTrace_left
    (a b : ℂ) (B : FamilyMatrix) :
    Matrix.trace
      ((d3InvariantNormalForm a b * B - B * d3InvariantNormalForm a b) *
       (d3InvariantNormalForm a b * B - B * d3InvariantNormalForm a b) *
       (d3InvariantNormalForm a b * B - B * d3InvariantNormalForm a b)) = 0 := by
  simp [d3InvariantNormalForm, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ]
  <;> ring

/-- The same repeated-eigenspace obstruction when the D₃-invariant matrix is
the second member of the pair. -/
theorem d3InvariantNormalForm_commutatorCubeTrace_right
    (a b : ℂ) (A : FamilyMatrix) :
    Matrix.trace
      ((A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A) *
       (A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A) *
       (A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A)) = 0 := by
  simp [d3InvariantNormalForm, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ]
  <;> ring

/-- If the first mass operator is fixed by D₃, its cubic commutator trace with
every partner vanishes. -/
theorem d3InvariantFirst_commutatorCubeTrace_eq_zero
    (A B : FamilyMatrix) (hA : IsD3InvariantMatrix A) :
    Matrix.trace ((A * B - B * A) * (A * B - B * A) *
      (A * B - B * A)) = 0 := by
  rw [d3InvariantMatrix_eq_normalForm A hA]
  exact d3InvariantNormalForm_commutatorCubeTrace_left
    (d3AverageDiagonal A) (d3AverageOffDiagonal A) B

/-- If the second mass operator is fixed by D₃, its cubic commutator trace
with every partner vanishes. -/
theorem d3InvariantSecond_commutatorCubeTrace_eq_zero
    (A B : FamilyMatrix) (hB : IsD3InvariantMatrix B) :
    Matrix.trace ((A * B - B * A) * (A * B - B * A) *
      (A * B - B * A)) = 0 := by
  rw [d3InvariantMatrix_eq_normalForm B hB]
  exact d3InvariantNormalForm_commutatorCubeTrace_right
    (d3AverageDiagonal B) (d3AverageOffDiagonal B) A

/-- A nonzero commutator-cube trace forces both mass operators to break D₃.
This is the general algebraic obstruction underlying the native CP witness. -/
theorem nonzero_commutatorCubeTrace_forces_both_D3_breaking
    (A B : FamilyMatrix)
    (htrace : Matrix.trace ((A * B - B * A) * (A * B - B * A) *
      (A * B - B * A)) ≠ 0) :
    ¬ IsD3InvariantMatrix A ∧ ¬ IsD3InvariantMatrix B := by
  constructor
  · intro hA
    exact htrace (d3InvariantFirst_commutatorCubeTrace_eq_zero A B hA)
  · intro hB
    exact htrace (d3InvariantSecond_commutatorCubeTrace_eq_zero A B hB)

/-! ### Native CP witness as a specialization of the general polynomial -/

/-- Complete D₃ coordinates of the native up-sector mass-squared matrix. -/
def nativeUpMassCoordinates : D3MassCoordinates :=
  d3MassCoordinatesOf cpUpMassSquared

/-- Complete D₃ coordinates of the native down-sector mass-squared matrix. -/
def nativeDownMassCoordinates (k : ℝ) : D3MassCoordinates :=
  d3MassCoordinatesOf (cpDownMassSquared k)

/-- The explicit native commutator matrix agrees with the commutator of the
closed-form up/down mass-squared matrices. -/
theorem cpMassCommutatorMatrix_eq_explicitMassMatrices (k : ℝ) :
    cpMassCommutatorMatrix k =
      cpUpMassSquared * cpDownMassSquared k -
        cpDownMassSquared k * cpUpMassSquared := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cpMassCommutatorMatrix, cpUpMassSquared, cpDownMassSquared,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> push_cast <;> ring

/-- The established native one-parameter CP trace is exactly the general
D₃-coordinate polynomial evaluated on its extracted up/down mass coordinates. -/
theorem nativeCPTrace_eq_d3CoordinateCPPolynomial (k : ℝ) :
    nativeCPTrace k =
      d3CoordinateCPPolynomial nativeUpMassCoordinates
        (nativeDownMassCoordinates k) := by
  have hUp :
      d3MassMatrixOfCoordinates nativeUpMassCoordinates = cpUpMassSquared := by
    simpa [nativeUpMassCoordinates] using
      d3MassMatrixOfCoordinates_d3MassCoordinatesOf cpUpMassSquared
  have hDown :
      d3MassMatrixOfCoordinates (nativeDownMassCoordinates k) =
        cpDownMassSquared k := by
    simpa [nativeDownMassCoordinates] using
      d3MassMatrixOfCoordinates_d3MassCoordinatesOf (cpDownMassSquared k)
  unfold nativeCPTrace
  rw [cpMassCommutator_eq,
    cpMassCommutatorMatrix_eq_explicitMassMatrices]
  rw [← hUp, ← hDown]
  rw [← d3CoordinateCPPolynomial_eq_massCommutatorTrace]

/-- The general coordinate polynomial recovers the exact native factorization
on the chosen one-parameter slice. -/
theorem nativeD3CoordinateCPPolynomial_eq_signCoordinate (k : ℝ) :
    d3CoordinateCPPolynomial nativeUpMassCoordinates
      (nativeDownMassCoordinates k) =
      (2511 : ℂ) / 64 *
        ((d3BreakingCoordinatesOf (cpDownMassSquared k)).sign)^3 *
        ((9 : ℂ) / 8 *
          (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign^2 +
          (3 * Complex.I / 4) *
            (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign + 35) := by
  rw [← nativeCPTrace_eq_d3CoordinateCPPolynomial,
    nativeCPTrace_eq_downD3SignCoordinate]

/-- At the native witness, the fully general D₃-coordinate polynomial equals
`-2976 i`. -/
theorem nativeD3CoordinateCPPolynomial_at_witness :
    d3CoordinateCPPolynomial nativeUpMassCoordinates
      (nativeDownMassCoordinates (-1)) = -2976 * Complex.I := by
  rw [← nativeCPTrace_eq_d3CoordinateCPPolynomial]
  exact nativeCPTrace_at_minus_one

end D3GeneralCP
end Physics
end Uroboraeus
