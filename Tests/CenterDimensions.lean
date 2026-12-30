/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:23:34 +08:00
-/
import CatLib.FusionCategory.Dimension.MoritaCategorical

/-! # Dimensions of categories with equivalent Drinfeld centers -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
universe u v

section
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D]

example (h : AreCategoricallyMoritaEquivalent.{u,v} k C D) :
    IsFusionCategory k (Center C) ↔ IsFusionCategory k (Center D) :=
  h.center_isFusion_iff

end

section
variable (k K : Type*) [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory K D]

example (e : Center C ≌ Center D) :
    TensorCategory.globalDim k C ≠ 0 ↔ TensorCategory.globalDim K D ≠ 0 :=
  intrinsicDim_ne_zero_iff_of_centerEquivalence k K e

end

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D]

example (e : Center C ≌ Center D) [e.functor.Monoidal] [e.functor.Linear k] :
    TensorCategory.globalDim k C ^ 2 = TensorCategory.globalDim k D ^ 2 :=
  intrinsicDim_sq_of_centerEquivalence k e

example (e : Center C ≌ Center D) [e.functor.Monoidal] [e.functor.Additive] [e.functor.Linear k] :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k :=
  globalFPDim_of_center_equivalence k e

example (h : AreCategoricallyMoritaEquivalent.{u,v} k C D) :
    TensorCategory.globalDim k C ≠ 0 ↔ TensorCategory.globalDim k D ≠ 0 :=
  h.intrinsicDim_ne_zero_iff

example [CharP k 2] (h : AreCategoricallyMoritaEquivalent.{u,v} k C D) :
    TensorCategory.globalDim k C = TensorCategory.globalDim k D :=
  h.intrinsicDim_char_two

end

#print axioms FiniteTensorCategory.isFusion_iff_of_equivalence
#print axioms globalFPDim_of_center_equivalence
#print axioms AreCategoricallyMoritaEquivalent.intrinsicDim_sq
#print axioms AreCategoricallyMoritaEquivalent.intrinsicDim_char_two
#print axioms AreCategoricallyMoritaEquivalent.intrinsicDim
