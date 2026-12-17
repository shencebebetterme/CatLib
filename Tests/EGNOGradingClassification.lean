/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:56:03 +08:00
-/
import CatLib.TensorCategory.Semisimple.GradingClassification
import CatLib.TensorCategory.Semisimple.CentralSeries

/-! EGNO 4.14.7–8 and 4.14.15 without a finite-rank assumption. -/

open CategoryTheory MonoidalCategory CatLib CatLib.GrothendieckRing
noncomputable section

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X)

local notation "B" => semisimpleBasedRingData k ss
local notation "U" => semisimpleUniversalGradingGroup k C

example (D : TensorSerreOverAdjoint C) (i : SimpleClass C) :
    (semisimpleUniversalGrading k C).degree i ∈ gradingSubcategoryOrderIso k ss D ↔ D.val i.rep :=
  mem_gradingSubcategoryOrderIso_iff k ss D i

example (H : Subgroup U) :
    gradingSubcategoryOrderIso k ss ((gradingSubcategoryOrderIso k ss).symm H) = H :=
  (gradingSubcategoryOrderIso k ss).apply_symm_apply H

example (d : (B).FaithfulGrading) (i : SimpleClass C) :
    (faithfulGradingClassification k ss ((B).gradingClass d)).val.val i.rep ↔
      d.grading.degree i = 1 := by
  rw [faithfulGradingClassification_neutral]
  exact SemisimpleGrading.component_rep_iff k d.grading 1 i

example : IsNilpotentFusion C ↔ (B).IsNilpotent :=
  semisimple_nilpotent_iff_basedRing k ss

#print axioms SemisimpleGrading.component_tensor
#print axioms semisimpleUniversalGrading_neutral
#print axioms gradingSubcategoryOrderIso
#print axioms mem_gradingSubcategoryOrderIso
#print axioms mem_gradingSubcategoryOrderIso_iff
#print axioms gradingSubcategoryOrderIso_symm_val
#print axioms faithfulGradingClassification
#print axioms faithfulGradingClassification_neutral
#print axioms faithfulGradingClassification_symm
#print axioms quotientGrading_universal_on_subcategory
#print axioms semisimple_commutator_test
#print axioms semisimple_commutatorSubcategory_support
#print axioms semisimple_tensorUpperCentral_support
#print axioms semisimple_tensorUpperCentral_trivial_iff
#print axioms semisimple_nilpotent_iff_basedRing
