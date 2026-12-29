/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:59:16 +08:00
-/
import CatLib.Classification.RankFour.RepD10.Realization
import CatLib.Classification.RankFour.RepD10.Quotient

/-! # The three dihedral braidings and their actual quotients -/

open CategoryTheory CatLib CatLib.FusionTable CatLib.TensorCategory CatLib.FusionCenter
open CatLib.RankFour.RepD10
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

section Arbitrary
variable {C D : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]
    [CategoryTheory.Category D] [FusionCategory ℂ D]
    {e : Fin 4 ≃ SimpleClass C} {f : Fin 4 ≃ SimpleClass D}
    (h : categoryTable ℂ e = RankFour.Model.repD10.table)
    (g : categoryTable ℂ f = RankFour.Model.repD10.table)

include h

example : Subsingleton (PivotalStructure C) := unique_pivot h

variable [BraidedCategory C] [BraidedCategory D]

example : ∃! t : Fin 3, Nonempty (LinearBraidedEquivalence ℂ C (Model t)) :=
  braided_normal_form h

example (r : RibbonStructure C) :
    ∃! t : Fin 3, IsRibbonEquivalent ℂ r.θ (ribbon t).θ :=
  ribbon_normal_form h r

example : Nonempty (RibbonStructure C) ∧ Subsingleton (RibbonStructure C) :=
  ⟨exists_ribbon h,subsingleton_ribbon h⟩

example : IsTensorEquivalent ℂ C (FDRep ℂ (DihedralGroup 5)) := tensor h

example (r : RibbonStructure C) :
    twistScalar ℂ r (e 2) ^ 5 = 1 ∧ twistScalar ℂ r (e 3) = (twistScalar ℂ r (e 2))⁻¹ :=
  ⟨twist_pow h r,twist_inv h r⟩

include g in
example (r : RibbonStructure C) (s : RibbonStructure D) :
    IsRibbonEquivalent ℂ r.θ s.θ ↔ twistScalar ℂ r (e 2) = twistScalar ℂ s (f 2) ∨
      twistScalar ℂ r (e 2) = (twistScalar ℂ s (f 2))⁻¹ :=
  ribbon_iff_twist h g r s

end Arbitrary

example (z : ℂ) : (∃ P : RibbonRealization.{1,0} ℂ laws,
    twistScalar ℂ P.ribbon (P.labels 2) = z) ↔ z ^ 5 = 1 := realizable_iff z

example : (∀ X Y : Model 0, Centralizes X Y) ∧ ¬ (∀ X Y : Model 1, Centralizes X Y) ∧
    ¬ (∀ X Y : Model 2, Centralizes X Y) := by
  simp only [model_symmetric_iff]
  decide

example : ¬ IsBraidedEquivalent ℂ (Model 1) (Model 2) := by
  rw [isBraidedEquivalent_iff_nonempty,model_braided_iff]
  decide

example : Nat.card BraidedClass = 3 ∧ Nat.card RibbonClass = 3 :=
  ⟨card_braided,card_ribbon⟩

example : Nat.card (Quotient RankFour.repD10_ribbon.toRealization.braidingSetoid) = 3 := by
  rw [card_braidings,ite_eq_left (show Quotient.mk _ RankFour.repD10_ribbon.toRealization = ordinary
    from rfl)]

example : Function.Bijective (RibbonRealization.forgetRibbon ℂ laws : RibbonClass → BraidedClass) :=
  forgetRibbon_bijective

example : IsMugerNondegenerate (Base 1) ∧ IsMugerNondegenerate (Base 2) ∧
    ¬ IsMugerNondegenerate (Base 0) := by
  simp only [base_nondegenerate_iff]
  decide

#print axioms CatLib.RankFour.RepD10.braided_classification
#print axioms CatLib.RankFour.RepD10.ribbon_classification
#print axioms CatLib.RankFour.RepD10.realizable_iff
#print axioms CatLib.RankFour.RepD10.regular_quotient_iff
#print axioms CatLib.RankFour.RepD10.card_braidings
