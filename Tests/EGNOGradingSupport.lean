/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:47:07 +08:00
-/
import CatLib.TensorCategory.Semisimple.GradingSupport

/-! EGNO 4.14.5 and 4.14.7 with no finiteness hypothesis on the simple labels. -/

open CategoryTheory MonoidalCategory CatLib CatLib.GrothendieckRing
noncomputable section

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X)

local notation "B" => semisimpleBasedRingData k ss

example (S : Set (SimpleClass C)) :
    adjointSubcategory (simpleSupport S) = simpleSupport ((B).adjointSupport S) :=
  semisimple_adjointSubcategory_support k ss S

example : adjointSubcategory (⊤ : ObjectProperty C) =
    simpleSupport ((B).adjointSupport Set.univ) :=
  semisimple_adjointSubcategory_top k ss

example (D : TensorSerreOverAdjoint C) (i : SimpleClass C) :
    i ∈ (gradingSupportOrderIso k ss D).val ↔ D.val i.rep := by simp

example (S : (B).ClosedOverAdjoint) (X : C) :
    ((gradingSupportOrderIso k ss).symm S).val X ↔ simpleSupport S.val X := by simp

include ss in
example : TensorSerreOverAdjoint C ≃o Subgroup (semisimpleUniversalGradingGroup k C) :=
  (gradingSupportOrderIso k ss).trans
    ((B).gradingSubgroupOrderIso (semisimpleBasedRingData_isUnital k ss))

#print axioms IsTensorSubcategory.iff_support_of_semisimple
#print axioms IsTensorSubcategory.serre_of_semisimple
#print axioms simpleSupport.tensor_of_reps
#print axioms simpleSupport.rightDual_of_reps
#print axioms adjointSubcategory_support_of_generators
#print axioms semisimple_unit_coeff_ne_zero_iff
#print axioms semisimpleDualRepIso
#print axioms semisimple_coeff_dual_ne_zero_iff
#print axioms IsTensorSubcategory.isClosedSupport
#print axioms simpleSupport.isTensor_of_isClosedSupport
#print axioms semisimple_adjointSubcategory_support
#print axioms semisimple_adjointSubcategory_top
#print axioms gradingSupportOrderIso
#print axioms mem_gradingSupportOrderIso
#print axioms gradingSupportOrderIso_symm_val
