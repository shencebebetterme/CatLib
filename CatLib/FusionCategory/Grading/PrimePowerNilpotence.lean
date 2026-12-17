/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:26:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.FusionCategory.Grading.PrimePowerTower

/-! # Nilpotence of complex fusion categories of prime-power dimension

Apply the cyclic grading theorem inside each successive neutral subcategory.
The resulting tower starts at the tensor unit and reaches the original
category after at most n extensions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Module
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem cyclicallyNilpotent_of_dimension_one (S : ClosedSimpleClasses ℂ C) (dim : S.fpDim = 1) :
    CyclicallyNilpotentSubcategory S.property := by
  let := S.fusionCategory
  have singleton := (fusionGlobalFPDim_eq_one_iff_unitClass (C := S.Category) ℂ).mp dim
  have units (i : SimpleClass C) : S.mem i ↔ i = fusionUnitClass ℂ := by
    refine ⟨fun hi => ?_,fun e => e ▸ S.unit⟩
    let j := S.simpleEquiv.symm ⟨i,hi⟩
    exact (congrArg Subtype.val (S.simpleEquiv.apply_symm_apply ⟨i,hi⟩)).symm.trans
      ((congrArg (fun l => (S.simpleEquiv l).val) (singleton j)).trans S.unit_label)
  have eq : S.property = IsSumOfTensorUnits := by
    funext X
    apply propext
    rw [← simpleSupport_unit_iff ℂ X]
    exact forall_congr' fun i => imp_congr_right fun _ => units i
  rw [eq,← tensorSerreClosure_unit ℂ]
  exact .trivial

/-- Each fusion subcategory of prime-power dimension has a cyclic extension
tower within the same ambient category. -/
theorem cyclicallyNilpotent_of_primePower {p n : ℕ} (hp : p.Prime)
    (S : ClosedSimpleClasses ℂ C) (dim : S.fpDim = ((p^n : ℕ) : ℝ)) :
    CyclicallyNilpotentSubcategory S.property := by
  induction n generalizing S with
  | zero => exact cyclicallyNilpotent_of_dimension_one S (by simpa using dim)
  | succ n ih =>
    let := S.fusionCategory
    let := SimpleClass.fintype ℂ S.Category
    obtain ⟨d,h⟩ := FusionGrading.exists_prime_grading (C := S.Category) hp (Nat.succ_ne_zero n) dim
    let : Fact p.Prime := ⟨hp⟩
    have eq := S.neutral_fpDim d h
    rw [dim,Nat.cast_pow, pow_succ'] at eq
    simp only [Fintype.card_multiplicative,ZMod.card] at eq
    have sub : (S.neutralLabels d).fpDim = ((p^n : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) eq).symm
    exact .extension (ih _ sub) S.isTensor (S.neutral_cyclicExtension d hp.pos h)

/-- EGNO 9.14.3 over ℂ. No braiding, grading or pivotal structure is input. -/
theorem nilpotent_of_primePower {p n : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((p^n : ℕ) : ℝ)) : IsNilpotentFusion C := by
  apply nilpotent_of_cyclicallyNilpotent ℂ
  simpa only [ClosedSimpleClasses.property_top] using cyclicallyNilpotent_of_primePower hp
    (⊤ : ClosedSimpleClasses ℂ C) (ClosedSimpleClasses.fpDim_top.trans dim)

end CatLib

