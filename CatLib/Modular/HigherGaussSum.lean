/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:26:06 +08:00
-/
module

public import CatLib.Modular.RibbonModularRelation
public import CatLib.Modular.RibbonTwistLevel

/-! # Higher Gauss sums and the common twist period

The equality case of the triangle inequality for squared simple dimensions
is the step recovering the twist order in Ng–Schauenburg, *Frobenius–Schur
indicators and exponents of spherical categories*, Theorem 5.5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical ComplexConjugate

/-- A positive weighted sum of phases equals its total weight only when
all phases are trivial, `∑ i, w i * z i = ∑ i, w i → ∀ i, z i = 1`. -/
theorem phases_eq_one_of_sum_eq_mass {I : Type*} [Fintype I] {w : I → ℝ} {z : I → ℂ}
    (pos : ∀ i, 0 < w i) (unit : ∀ i, ‖z i‖ = 1)
    (h : ∑ i, (w i : ℂ) * z i = ∑ i, (w i : ℂ)) (i : I) : z i = 1 := by
  have bound (j : I) (_ : j ∈ Finset.univ) : w j * (z j).re ≤ w j :=
    mul_le_of_le_one_right (pos j).le ((Complex.re_le_norm _).trans_eq (unit j))
  have re := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at re
  have maximal := (Finset.sum_eq_sum_iff_of_le bound).mp re i (Finset.mem_univ _)
  have eq := mul_left_cancel₀ (pos i).ne' (maximal.trans (mul_one (w i)).symm)
  have sq := Complex.norm_sub_one_sq_eq_of_norm_eq_one (unit i)
  rw [eq, sub_self, mul_zero] at sq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp sq))

namespace FusionCenter

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "d" => ribbonSimpleDimension r
local notation "θ" => twistScalar ℂ r

/-- The higher Gauss sum `τₙ(C) = ∑ i, d i ^ 2 * θ i ^ n` of a complex
ribbon fusion category. No positivity assumption on the ribbon is needed. -/
def higherGaussSum (n : ℕ) : ℂ := ∑ i, d i ^ 2 * θ i ^ n

/-- The first higher Gauss sum recovers the usual sum `τ₁ = ∑ i, θ i * d i ^ 2`. -/
@[simp] theorem higherGaussSum_one : higherGaussSum r 1 = ribbonGaussSum r := by
  simp [higherGaussSum, ribbonGaussSum, mul_comm]

/-- The common twist period divides `n` exactly when `τₙ(C) = dim(C)`. -/
theorem higherGaussSum_eq_dimension_iff (n : ℕ) :
    higherGaussSum r n = ∑ i, d i ^ 2 ↔ ribbonTwistLevel r ∣ n := by
  rw [ribbonTwistLevel_dvd_iff]
  constructor
  · intro h
    have weight (i) : d i ^ 2 = ((‖d i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        ribbonSimpleDimension_real, sq]
    simp only [higherGaussSum, weight] at h
    exact phases_eq_one_of_sum_eq_mass
      (fun i => sq_pos_of_pos (norm_pos_iff.mpr (ribbonSimpleDimension_ne_zero r i)))
      (fun i => by rw [norm_pow, ribbonTwist_norm_one, one_pow]) h
  · intro h
    simp [higherGaussSum, h]

end FusionCenter
end CatLib
