/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Coefficient formulas adapted from quantum-topology 4934c65,
Lemmas/Associator/PentagonHexagon/Series.lean.
-/
module

public import CatLib.LieTheory.KZCurvature
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.FreeAlgebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! # The parameter in Drinfeld's hexagons

We test identities of infinitesimal braids in representations. The pentagon
with just one nonzero residue kills the degree-one term. Subtracting two
hexagons in degree two then cancels *all* associator terms. What remains is a
scalar multiple of a commutator, detected already by two-by-two matrices.

This proves the uniqueness assertion of Furusho's pentagon theorem (R1189)
using just the first hexagon. The coproduct identity in positive degrees
and the second hexagon are unnecessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory.KZ
open PowerSeries
set_option maxHeartbeats 800000
variable {A : Type*} [Ring A]

/-- The constant term of a product. -/
private theorem degreeZero (f g : PowerSeries A) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_zero_eq_constantCoeff]

/-- The coefficient of degree one of a product of series with constant term `1`. -/
private theorem degreeOne {f g : PowerSeries A} (hf : coeff 0 f = 1) (hg : coeff 0 g = 1) :
    coeff 1 (f * g) = coeff 1 f + coeff 1 g := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
    Finset.sum_pair (by decide), hf, hg, one_mul, mul_one, add_comm]

/-- The coefficient of degree two of a product of series with constant term `1`. -/
private theorem degreeTwo {f g : PowerSeries A} (hf : coeff 0 f = 1) (hg : coeff 0 g = 1) :
    coeff 2 (f * g) = coeff 2 f + coeff 1 f * coeff 1 g + coeff 2 g := by
  rw [coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), hf, hg, one_mul, mul_one]
  abel

private theorem inverse_low {f : PowerSeries A} (h : coeff 0 f = 1) (g : coeff 1 f = 0) :
    coeff 0 (Ring.inverse f) = 1 ∧ coeff 1 (Ring.inverse f) = 0 := by
  have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply,h]
    exact isUnit_one)
  have e := Ring.mul_inverse_cancel f hu
  have hz := congrArg (coeff 0) e
  rw [degreeZero,h,one_mul,coeff_one,ite_eq_left rfl] at hz
  have ht := congrArg (coeff 1) e
  rw [degreeOne h hz,g,zero_add,coeff_one,ite_eq_right (by decide)] at ht
  exact ⟨hz,ht⟩

variable [Algebra ℂ A]

/-- Formal exponential of a scaled residue. -/
def residueExp (c : ℂ) (x : A) : PowerSeries A :=
  PowerSeries.mk fun n => (c ^ n / n.factorial) • x ^ n

/-- The first Drinfeld hexagon on residues x = t₁₃, y = t₂₃, z = t₁₂. -/
def FirstHexagon (Φ : A → A → PowerSeries A) (μ : ℂ) (x y z : A) : Prop :=
  residueExp (μ / 2) (x + y) =
    Φ x z * residueExp (μ / 2) x * Ring.inverse (Φ x y) * residueExp (μ / 2) y * Φ z y

/-- Comparing in degree two isolates the commutator without computing any
of the quadratic coefficients of the associator. -/
theorem FirstHexagon.quadratic {Φ : A → A → PowerSeries A} {μ : ℂ} {x y z : A}
    (h : FirstHexagon Φ μ x y z)
    (h₀ : ∀ a b, coeff 0 (Φ a b) = 1) (h₁ : ∀ a b, coeff 1 (Φ a b) = 0) :
    (μ ^ 2 / 8) • (y * x - x * y) =
      coeff 2 (Φ x z) + coeff 2 (Ring.inverse (Φ x y)) + coeff 2 (Φ z y) := by
  have e₀ (a : A) : coeff 0 (residueExp (μ / 2) a) = 1 := by simp [residueExp]
  have e₁ (a : A) : coeff 1 (residueExp (μ / 2) a) = (μ / 2) • a := by simp [residueExp]
  have e₂ (a : A) : coeff 2 (residueExp (μ / 2) a) = ((μ / 2)^2 / 2) • a ^ 2 := by
    simp [residueExp,Nat.factorial]
  obtain ⟨u,v⟩ := inverse_low (h₀ x y) (h₁ x y)
  have eq := congrArg (coeff 2) h
  simp only [degreeTwo, degreeOne, degreeZero, h₀, h₁, e₀, e₁, e₂, u, v,
    zero_add, add_zero, zero_mul, mul_zero, mul_one] at eq
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,pow_two,add_mul,mul_add] at eq
  calc
    _ = ((μ / 2)^2 / 2) • ((x + y) * (x + y)) -
          ((μ / 2)^2 / 2) • (x * x) -
          ((μ / 2)^2 / 2) • (y * y) - ((μ / 2)^2) • (x * y) := by
            simp only [add_mul,mul_add]
            module
    _ = _ := by
      simp only [add_mul,mul_add,pow_two]
      rw [eq]
      abel

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Infinitesimal braid relations on a single triangle, as in the curvature
criterion for the KZ connection. -/
def ResidueTriple (x y z : A) : Prop :=
  ⁅x + y,z⁆ = 0 ∧ ⁅y + z,x⁆ = 0 ∧ ⁅z + x,y⁆ = 0

/-- The pentagon evaluated at a representation of the four-strand
infinitesimal braid algebra. The edges are ordered 12, 13, 14, 23, 24, 34. -/
def Pentagon (Φ : A → A → PowerSeries A) : Prop :=
  ∀ a b c d e f : A, ResidueTriple a b d → ResidueTriple a c e →
    ResidueTriple b c f → ResidueTriple d e f → ⁅a,f⁆ = 0 → ⁅b,e⁆ = 0 → ⁅c,d⁆ = 0 →
      Φ a (d + e) * Φ (b + d) f = Φ d f * Φ (a + b) (e + f) * Φ a d

omit [Algebra ℂ A] in
/-- Two degenerate pentagons suffice to eliminate the linear term. -/
theorem Pentagon.linear_zero {Φ : A → A → PowerSeries A} (h : Pentagon Φ)
    (h₀ : ∀ a b, coeff 0 (Φ a b) = 1)
    (h₁ : ∀ a b, coeff 1 (Φ a b) = coeff 1 (Φ a 0) + coeff 1 (Φ 0 b)) (x y : A) :
    coeff 1 (Φ x y) = 0 := by
  have e := h x 0 0 0 0 0
  have f := h 0 0 0 0 0 y
  simp [ResidueTriple] at e f
  have p := congrArg (coeff 1) e
  have q := congrArg (coeff 1) f
  simp only [degreeOne, degreeZero, h₀, mul_one] at p q
  rw [h₁]
  have hx : coeff 1 (Φ x 0) = 0 := by
    exact add_left_cancel (((add_comm _ _).trans p).symm.trans (add_zero _).symm)
  have hy : coeff 1 (Φ 0 y) = 0 := by
    rw [add_assoc,← add_comm (coeff 1 (Φ 0 y)) (coeff 1 (Φ 0 0))] at q
    exact add_right_cancel (q.symm.trans (zero_add _).symm)
  rw [hx,hy,zero_add]

/-- A single noncommuting pair of residues in a representation detects the
parameter up to sign. -/
theorem FirstHexagon.eq_or_eq_neg {Φ : A → A → PowerSeries A} {μ ν : ℂ} {x y z : A}
    (hμ : FirstHexagon Φ μ x y z) (hν : FirstHexagon Φ ν x y z)
    (xy : y * x ≠ x * y) (h : Pentagon Φ)
    (h₀ : ∀ a b, coeff 0 (Φ a b) = 1)
    (h₁ : ∀ a b, coeff 1 (Φ a b) = coeff 1 (Φ a 0) + coeff 1 (Φ 0 b)) :
    μ = ν ∨ μ = -ν := by
  have e := h.linear_zero h₀ h₁
  have sq := smul_left_injective ℂ (sub_ne_zero.mpr xy)
    ((hμ.quadratic h₀ e).trans (hν.quadratic h₀ e).symm)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp ((div_left_inj' (by norm_num : (8 : ℂ) ≠ 0)).mp sq)

/-- Formal substitution in the noncommuting variables of a Drinfeld series. -/
def evaluate (Φ : PowerSeries (FreeAlgebra ℂ (Fin 2))) (a b : A) : PowerSeries A :=
  PowerSeries.map (FreeAlgebra.lift ℂ ![a,b]).toRingHom Φ

/-- The pentagon determines the hexagon parameter up to sign. It suffices
to test two-dimensional representations. Only the normalization and the
homogeneity in degree one of the formal series are used. -/
theorem hexagon_parameter_unique (Φ : PowerSeries (FreeAlgebra ℂ (Fin 2)))
    (h₀ : coeff 0 Φ = 1)
    (h₁ : ∃ a b : ℂ, coeff 1 Φ = a • FreeAlgebra.ι ℂ 0 + b • FreeAlgebra.ι ℂ 1)
    (h : Pentagon (A := Matrix (Fin 2) (Fin 2) ℂ) (evaluate Φ))
    {μ ν : ℂ}
    (hμ : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, ResidueTriple x y z →
      FirstHexagon (evaluate Φ) μ x y z)
    (hν : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, ResidueTriple x y z →
      FirstHexagon (evaluate Φ) ν x y z) : μ = ν ∨ μ = -ν := by
  let x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have t : ResidueTriple x y (-(x + y)) := by
    unfold ResidueTriple
    rw [show y + -(x + y) = -x by abel, show -(x + y) + x = -y by abel]
    simp only [lie_neg, neg_lie, lie_self, neg_zero, and_self]
  apply (hμ _ _ _ t).eq_or_eq_neg (hν _ _ _ t) _ h
  · intro a b
    simp [evaluate,coeff_map,h₀]
  · obtain ⟨u,v,h₁⟩ := h₁
    intro a b
    simp [evaluate,coeff_map,h₁]
  · intro eq
    have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) eq
    simp [x,y] at e

end CatLib.LieTheory.KZ
