/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:26:45 +08:00
-/
module

import CatLib.FusionCategory.Grading.EtaleNeutralFunctor

/-! # The neutral free module functor and the adjoint subcategory -/

open CategoryTheory MonoidalCategory CatLib
open scoped Classical
noncomputable section
attribute [local instance] FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 5000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) (γ : FusionGrading k C G)

-- Normality of the degree support suffices even for an infinite grading group.
example [(ha.degreeSupport γ).Normal] :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (RightModules A)
    (ha.freeNeutral γ).IsEquivalence ↔ (Nat.card (ha.degreeSupport γ) : ℝ) = fusionFPDim k A :=
  (ha.freeNeutral_isEquivalence_iff γ).trans (ha.degreeSupport_card_eq_iff γ).symm

-- Faithfulness supplies normality. The conclusion is an actual tensor equivalence.
example (hf : γ.IsFaithful) (e : fusionFPDim k A = Nat.card (ha.degreeSupport γ)) :
    letI := RightModules.fusion k A ha
    letI := SimpleClass.fintype k (RightModules A)
    letI := ha.degreeSupport_normal γ hf
    TensorCategory.IsTensorEquivalent k (γ.Component 1) ((ha.moduleGrading γ).Component 1) := by
  let := ha.degreeSupport_normal γ hf
  exact ha.freeNeutral_tensorEquivalent γ ((ha.degreeSupport_card_eq_iff γ).mp e.symm)

#print axioms CatLib.IsConnectedEtaleAlgebraObject.freeNeutral
#print axioms CatLib.IsConnectedEtaleAlgebraObject.freeNeutralMonoidal
#print axioms CatLib.IsConnectedEtaleAlgebraObject.freeNeutral_dominant
#print axioms CatLib.IsConnectedEtaleAlgebraObject.freeNeutral_index
#print axioms CatLib.IsConnectedEtaleAlgebraObject.freeNeutral_isEquivalence_iff
#print axioms CatLib.IsConnectedEtaleAlgebraObject.freeNeutral_tensorEquivalent
#print axioms CatLib.IsConnectedEtaleAlgebraObject.moduleGrading_universal_iff
#print axioms CatLib.IsConnectedEtaleAlgebraObject.module_adjoint_dim_eq_iff
