/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:10:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerTransfer
public import CatLib.FusionCategory.Grading.PrimePowerSolvability

/-! # The cyclic tower over the original field (EGNO 9.14.3)

Apply the transferred grading inside each fusion subcategory. This
constructs the whole tower over the given field of characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [FusionCategory k C]

/-- A closed set of simple labels of prime-power dimension is built by
cyclic extensions from the tensor unit. -/
theorem cyclicallyNilpotent_of_primePower_of_charZero [Fintype (SimpleClass C)] {p n : ℕ}
    (hp : p.Prime) (S : ClosedSimpleClasses k C) (dim : S.fpDim = ((p^n : ℕ) : ℝ)) :
    CyclicallyNilpotentSubcategory S.property := by
  induction n generalizing S with
  | zero =>
    let := S.fusionCategory
    have one := (fusionGlobalFPDim_eq_one_iff_unitClass (C := S.Category) k).mp
      (show S.fpDim = 1 by simpa using dim)
    have eq : S.property = IsSumOfTensorUnits := by
      funext X
      apply propext
      rw [← simpleSupport_unit_iff k X]
      refine forall_congr' fun i => imp_congr_right fun _ => ⟨fun hi => ?_,fun h => h ▸ S.unit⟩
      let j := S.simpleEquiv.symm ⟨i,hi⟩
      exact (congrArg Subtype.val (S.simpleEquiv.apply_symm_apply ⟨i,hi⟩)).symm.trans
        ((congrArg (fun l => (S.simpleEquiv l).val) (one j)).trans S.unit_label)
    rw [eq,← tensorSerreClosure_unit k]
    exact .trivial
  | succ n ih =>
    let := S.fusionCategory
    let := SimpleClass.fintype k S.Category
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨d,h⟩ := FusionGrading.exists_prime_grading_of_charZero k
      (C := S.Category) hp (Nat.succ_ne_zero n) dim
    refine .extension (ih (S.neutralLabels d) ?_) S.isTensor (S.neutral_cyclicExtension d hp.pos h)
    have e := S.neutral_fpDim d h
    rw [dim,Nat.cast_pow,pow_succ'] at e
    simp only [Fintype.card_multiplicative,ZMod.card] at e
    rw [Nat.cast_pow]
    exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) e).symm

/-- EGNO 9.14.3. The category itself is nilpotent. -/
theorem nilpotent_of_primePower_of_charZero {p n : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^n : ℕ) : ℝ)) : IsNilpotentFusion C := by
  let := SimpleClass.fintype k C
  apply nilpotent_of_cyclicallyNilpotent k
  simpa only [ClosedSimpleClasses.property_top] using cyclicallyNilpotent_of_primePower_of_charZero k hp
    (⊤ : ClosedSimpleClasses k C) (ClosedSimpleClasses.fpDim_top.trans dim)

/-- The prime-power case of categorical Burnside (EGNO 9.15.9). -/
theorem solvable_of_primePower_of_charZero {p n : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^n : ℕ) : ℝ)) : IsSolvableFusion k C := by
  let := SimpleClass.fintype k C
  apply solvable_of_cyclicallyNilpotent
  simpa only [ClosedSimpleClasses.property_top] using cyclicallyNilpotent_of_primePower_of_charZero k hp
    (⊤ : ClosedSimpleClasses k C) (ClosedSimpleClasses.fpDim_top.trans dim)

end CatLib
