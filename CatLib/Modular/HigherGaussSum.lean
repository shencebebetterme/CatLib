/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:26:06 +08:00
-/
module
public import CatLib.Analysis.Phases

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
