/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:46:05 +08:00
-/
import CatLib.Classification.RankFour.RepA4.Ordinary
import CatLib.Classification.RankFour.RepA4.Quotient

/-! # Braided and ribbon classification of the A₄ representation rule -/

open CategoryTheory MonoidalCategory CatLib CatLib.TensorCategory CatLib.FusionCenter
open CatLib.RankFour.RepA4 CatLib.Deequivariantization
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

example : Nat.card (Quotient braidedRel) = 2 ∧ Nat.card (Quotient ribbonRel) = 2 :=
  ⟨card_braided,card_ribbon⟩

example : ¬ IsBraidedEquivalent ℂ (Model true) (Model false) := by
  rw [braided_iff_symmetry (table true) (table false),model_symmetric_iff,model_symmetric_iff]
  simp

example : IsBraidedEquivalent ℂ (Model false) (FDRep ℂ (alternatingGroup (Fin 4))) ∧
    ¬ IsBraidedEquivalent ℂ (Model true) (FDRep ℂ (alternatingGroup (Fin 4))) := by
  simp [model_ordinary_iff]

example (b : Bool) : twistScalar ℂ (triality b).ribbon (labels b 1) =
    if b then -1 else 1 := by
  rw [triplet_twist]
  cases b <;> simp [BoolSign.sign]

example : IsMugerNondegenerate (Plane true) ∧ ¬ IsMugerNondegenerate (Plane false) := by
  simp [plane_nondegenerate_iff]

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repA4.table)
    (r : RibbonStructure C)
include h

example : ∃! b, IsRibbonEquivalent ℂ r.θ (triality b).ribbon.θ :=
  ribbon_normal_form h r

example : ¬ r.IsModular ℂ := not_modular h r

example (F : FDRep ℂ Three ⥤ C) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful] :
    letI := braidedFusion F (embedding_central h F)
    IsBraidedEquivalent ℂ (Modules F) LowRankPointed.Label.threeFermion.Model ↔
      ¬ ∀ X Y : C, Centralizes X Y := by
  let := braidedFusion F (embedding_central h F)
  change IsBraidedEquivalent ℂ (Modules F) (Plane true) ↔ _
  rw [regular_quotient_iff h F r,symmetric_iff h r]
  rcases sq_eq_one_iff.mp (twist_sq h r) with t|t <;> norm_num [BoolSign.sign,t]

#print axioms CatLib.RankFour.RepA4.braided_normal_form
#print axioms CatLib.RankFour.RepA4.ribbon_iff
#print axioms CatLib.RankFour.RepA4.braided_reverse
#print axioms CatLib.RankFour.RepA4.model_ordinary_ribbon
#print axioms CatLib.RankFour.RepA4.center_eq_pointed_iff
#print axioms CatLib.RankFour.RepA4.regular_quotient_iff
#print axioms CatLib.RankFour.RepA4.regular_nondegenerate_iff
#print axioms CatLib.RankFour.RepA4.card_braided
#print axioms CatLib.RankFour.RepA4.card_ribbon
#print axioms CatLib.RankFour.RepA4.card_nondegenerate
#print axioms CatLib.RankFour.RepA4.card_modular
