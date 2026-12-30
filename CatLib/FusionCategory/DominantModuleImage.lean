/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:54:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.RelativeFusion
public import CatLib.FusionCategory.EtaleAdjoint
public import CatLib.TensorCategory.Condensation.AdjointTensor
public import CatLib.TensorCategory.ExactSequence.Central.Reconstruction
public import CatLib.TensorCategory.Module.FreeTransport

/-! # The module equivalence for any étale algebra in a dominant image

Both the algebra and its modules are mapped by the same lax monoidal right
adjoint.  The underlying equivalence does not require a braiding on the
source, or compatibility with the braiding on the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsDominant
open CategoryTheory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} {R : D ⥤ C} [R.LaxMonoidal] {B : D} [MonObj B]

/-- The concrete right adjoint image is an equivalence on all right modules. -/
theorem laxImage_rightAdjoint [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F) (h : IsEtaleAlgebraObject B) :
    (RightModules.laxImage R (Mon.mk B)).IsEquivalence :=
  RightModules.laxImage_isEquivalence a (Mon.mk B) (dom.exists_retract k) h.2
    (h.rightAdjoint_separable (k := k) a)

/-- For a braided functor, this specific module equivalence is linear
and strong monoidal for the canonical tensor constraints, including
when the étale algebra is disconnected. -/
theorem rightModules_rightAdjoint [BraidedCategory C] [F.Braided] [F.Linear k]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F) (h : IsEtaleAlgebraObject B) :
    letI := h.1
    letI := (h.rightAdjoint (k := k) a).1
    let H := RightModules.laxImage R (Mon.mk B)
    H.IsEquivalence ∧ H.Linear k ∧ Nonempty H.Monoidal := by
  let := h.1
  let := (h.rightAdjoint (k := k) a).1
  let := linearRight k a
  let := laxBraidedRightAdjoint a
  exact ⟨dom.laxImage_rightAdjoint a h, RightModules.map_linear R B k,
    ⟨RightModules.laxImageMonoidalOfAdjoint a (CommMon.mk B) (dom.exists_retract k) h.2⟩⟩

end CatLib.IsDominant
