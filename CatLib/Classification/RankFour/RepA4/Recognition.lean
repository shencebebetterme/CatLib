/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:37:53 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.ModelTable
public import CatLib.Classification.RankFour.RepA4.Reduction
public import CatLib.Classification.RankFour.RepA4.Rigidity
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.TensorCategory.Equivalence.BraidedModels

/-! # Braided and ribbon recognition for the A₄ representation rule

The complete invariant is the exceptional twist. The two allowed values
are distinguished by symmetry. Reversing the braiding fixes each class.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "T" => RankFour.Model.repA4.table

open FusionCenter TensorCategory
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {e : Fin 4 ≃ SimpleClass C} {f : Fin 4 ≃ SimpleClass D}
    (h : categoryTable ℂ e = T) (k : categoryTable ℂ f = T)
    [BraidedCategory C] [BraidedCategory D]

include h

theorem model_parameter (r : RibbonStructure C) :
    ∃ b, Nonempty (LinearBraidedEquivalence ℂ C (Model b)) ∧
      twistScalar ℂ r (e 1) = (BoolSign.sign b : ℂ) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨b,⟨E⟩⟩ := braided_model h
  exact ⟨b,⟨E⟩,(twist_map h (table b) r (triality b).ribbon E).trans (triplet_twist b)⟩

theorem twist_sq (r : RibbonStructure C) : twistScalar ℂ r (e 1) ^ 2 = 1 := by
  obtain ⟨b,_,t⟩ := model_parameter h r
  rw [t,← Units.val_pow_eq_pow_val,spin_sq]
  rfl

attribute [local instance] Abelian.hasFiniteBiproducts

theorem not_nondegenerate : ¬ IsMugerNondegenerate C := by
  let := SimpleClass.fintype ℂ C
  let := BraidedFusionCategory.ofExisting ℂ C
  intro nd
  have t := transparent h ((invertible_iff h (e 2)).mpr (e.injective.ne (by decide)))
  have eq := (isMugerNondegenerate_iff ℂ).mp nd (e 2) (fun j => t j.rep trivial)
  have unit := (RankFour.Model.repA4.table_laws.simple_labels ℂ e h).1
  exact e.injective.ne (by decide : (2 : Fin 4) ≠ 0) (eq.trans unit.symm)

theorem not_modular (r : RibbonStructure C) : ¬ r.IsModular ℂ :=
  let := BraidedFusionCategory.ofExisting ℂ C
  mt (r.isMugerNondegenerate_of_isModular ℂ) (not_nondegenerate h)

section Comparison
include k

theorem braided_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    IsBraidedEquivalent ℂ C D ↔ twistScalar ℂ r (e 1) = twistScalar ℂ s (f 1) := by
  rw [isBraidedEquivalent_iff_nonempty]
  refine ⟨fun ⟨E⟩ => twist_map h k r s E,fun t => ?_⟩
  obtain ⟨b,⟨E⟩,tb⟩ := model_parameter h r
  obtain ⟨c,⟨F⟩,tc⟩ := model_parameter k s
  obtain rfl : b = c := spin_injective (Units.ext (tb.symm.trans (t.trans tc)))
  exact ⟨E.trans F.symm⟩

theorem ribbon_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    IsRibbonEquivalent ℂ r.θ s.θ ↔ twistScalar ℂ r (e 1) = twistScalar ℂ s (f 1) := by
  let := unique_pivot h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (braided_iff h k r s)

/-- Braided recognition requires no chosen twist. -/
theorem braided_iff_symmetry :
    IsBraidedEquivalent ℂ C D ↔ ((∀ X Y : C, Centralizes X Y) ↔ ∀ X Y : D, Centralizes X Y) := by
  obtain ⟨r⟩ := ribbon h
  obtain ⟨s⟩ := ribbon k
  rw [braided_iff h k r s,symmetric_iff h r,symmetric_iff k s]
  rcases sq_eq_one_iff.mp (twist_sq h r) with a|a <;>
    rcases sq_eq_one_iff.mp (twist_sq k s) with b|b <;> norm_num [a,b]

end Comparison

/-- The actual equivariantization model is unique up to braided equivalence. -/
theorem braided_normal_form :
    ∃! b, Nonempty (LinearBraidedEquivalence ℂ C (Model b)) := by
  obtain ⟨r⟩ := ribbon h
  obtain ⟨b,p,t⟩ := model_parameter h r
  refine ⟨b,p,fun c ⟨E⟩ => spin_injective (Units.ext ?_)⟩
  exact (triplet_twist c).symm.trans ((twist_map h (table c) r (triality c).ribbon E).symm.trans t)

/-- With a ribbon structure the same sign selects the unique ribbon model. -/
theorem ribbon_normal_form (r : RibbonStructure C) :
    ∃! b, IsRibbonEquivalent ℂ r.θ (triality b).ribbon.θ :=
  (r.existsUnique_model_iff_of_unique_pivot Model ℂ (fun i => (triality i).ribbon)
    (unique_pivot h)).mpr (braided_normal_form h)

theorem braided_reverse :
    @IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ _ (reverseBraiding C) := by
  obtain ⟨r⟩ := ribbon h
  apply (@braided_iff C C _ _ _ _ e e h h _ (reverseBraiding C) r r.reverse).mpr
  rw [reverseRibbon_twist_over ℂ r]
  rcases sq_eq_one_iff.mp (twist_sq h r) with a|a <;> simp [a]

omit h in
/-- Only the model with trivial quadratic form is symmetric. -/
theorem model_symmetric_iff (b : Bool) : (∀ X Y : Model b, Centralizes X Y) ↔ b = false := by
  rw [symmetric_iff (table b) (triality b).ribbon,triplet_twist]
  cases b <;> norm_num [BoolSign.sign]

end CatLib.RankFour.RepA4
