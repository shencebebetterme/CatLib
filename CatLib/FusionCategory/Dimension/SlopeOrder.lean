/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:36:26 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PivotalSlope
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The order of the pivotal slope -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
set_option backward.isDefEq.respectTransparency false

section
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C)

/-- Detect powers of the slope automorphism on simple representatives. -/
theorem pivotalSlopeAut_pow_eq_one_iff (m : ℕ) :
    pivotalSlopeAut k p ^ m = 1 ↔ ∀ i, pivotalSlope k p i ^ m = 1 := by
  have h (i : SimpleClass C) :
      (pivotalSlopeAut k p ^ m).app i.rep = pivotalSlope k p i ^ m • 𝟙 i.rep := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_app, one_smul]
    | succ m ih =>
      rw [pow_succ, pow_succ, mul_app, ih, pivotalSlopeAut_app,
        Linear.smul_comp, Category.id_comp, smul_smul]
  constructor
  · intro e i
    apply smul_left_injective k (id_nonzero i.rep)
    change pivotalSlope k p i ^ m • 𝟙 i.rep = (1 : k) • 𝟙 i.rep
    rw [← h, e, one_app, one_smul]
  · intro e
    apply TensorIdentityAut.ext
    intro X
    apply hom_ext_from_simple k
    intro i f
    rw [naturality, naturality, h, e, one_smul, one_app]

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The order of the family of ratios on all simple classes. -/
def slopeOrder (p : PivotalStructure C) : ℕ := orderOf (pivotalSlope ℂ p)

theorem slopeOrder_dvd_iff (p : PivotalStructure C) (m : ℕ) :
    slopeOrder p ∣ m ↔ ∀ i, pivotalSlope ℂ p i ^ m = 1 := by
  rw [slopeOrder, orderOf_dvd_iff_pow_eq_one, funext_iff]
  simp only [Pi.pow_apply, Pi.one_apply]

/-- Computing the order on simple objects gives the order of the tensor automorphism. -/
theorem orderOf_pivotalSlopeAut (p : PivotalStructure C) :
    orderOf (pivotalSlopeAut ℂ p) = slopeOrder p := by
  have h (m : ℕ) : orderOf (pivotalSlopeAut ℂ p) ∣ m ↔ slopeOrder p ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, pivotalSlopeAut_pow_eq_one_iff, slopeOrder_dvd_iff]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

end CatLib
