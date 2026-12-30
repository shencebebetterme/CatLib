/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:46:21 +08:00
-/
import CatLib.Classification.RankFour.RepA4.Unitary

/-! # Tensor classes, separation and the image of the braiding forgetful map -/

open CategoryTheory MonoidalCategory CatLib CatLib.TensorCategory CatLib.RankFour.RepA4
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

example : Nat.card (Quotient tensorRel) = 2 ∧ Nat.card (Quotient braidedRel) = 2 ∧
    Nat.card (Quotient ribbonRel) = 2 := ⟨card_tensor,card_braided,card_ribbon⟩

example : IsTensorEquivalent ℂ (Model true) (Model false) :=
  (forget_model true).symm.trans (forget_model false)

example : Nonempty (BraidedCategory (Triality.Model 0)) :=
  (Triality.braidable_iff 0).mpr rfl

example : ¬ Nonempty (BraidedCategory (Triality.Model 1)) := by
  rw [Triality.braidable_iff]
  decide +kernel

example (P : BraidedModel) : tensorInvariant P.toRealization = 1 := tensorInvariant_forget P

example : FusionTable.UnitaryRealization.unitaryTensorCount RankFour.Model.repA4.table_laws = 2 :=
  card_unitary

example (P : FusionTable.Realization ℂ RankFour.Model.repA4.table_laws) :
    Nonempty (GradedHilbert.UnitaryModel P.C) := unitaryModel P

example (Q : FusionTable.UnitaryRealization RankFour.Model.repA4.table_laws) :
    ∃! i, ∃ (F : Q.C ⥤ (Triality.unitaryRealization i).C) (_ : F.Monoidal),
      IsUnitaryMonoidalEquivalence F := unitary_normal_form Q

example : ¬ Nonempty (BraidedCategory (Triality.unitaryRealization 1).C) :=
  mt (Triality.unitary_braidable_iff 1).mp (by decide +kernel)

#print axioms CatLib.RankFour.RepA4.Triality.unitary_labels
#print axioms CatLib.RankFour.RepA4.unitaryModel
#print axioms CatLib.RankFour.RepA4.unitary_normal_form
#print axioms CatLib.RankFour.RepA4.card_unitary

variable {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repA4.table)
    {f : Fin 4 ≃ SimpleClass D} (s : categoryTable ℂ f = RankFour.Model.repA4.table)
include h

example : ∃! i : ZMod 2, IsTensorEquivalent ℂ C (Triality.Model i) := tensor_normal_form h

example : IsTensorEquivalent ℂ C D ↔ loop h = loop s := tensor_iff h s

example : Nonempty (BraidedCategory C) ↔ loop h = 3 := braidable_iff_loop h

example : Nonempty (BraidedCategory C) ↔
    IsTensorEquivalent ℂ C (FDRep ℂ (alternatingGroup (Fin 4))) := braidable_iff h
