/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:46:00 +08:00
-/
module

public import CatLib.TensorCategory.Center.DimensionModule
public import CatLib.TensorCategory.Center.DimensionRatio
public import CatLib.TensorCategory.Module.ExactCenter

/-!
# FP dimension under tensor equivalences and the dual center

A tensor equivalence is dominant, so the equality criterion in EGNO 6.3.4
applies. Applying this fact to the central action functor gives equality of
the two center dimensions in EGNO 7.16.7, independently of the square formula.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]

/-- A linear tensor equivalence of finite tensor categories preserves global FP dimension. -/
theorem FiniteTensorCategory.globalFPDim_equivalence {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive] [e.functor.Linear k] :
    globalFPDim k C = globalFPDim k D := by
  let : IsTensorFunctor k e.functor := { exactSeq := fun _ h => h.map_of_exact _ }
  have dom : IsDominant e.functor := fun Y =>
    ⟨e.inverse.obj Y, e.functor.obj (e.inverse.obj Y), 𝟙 _, (e.counitIso.app Y).hom,
      inferInstance, inferInstance⟩
  exact (IsTensorFunctor.surjectiveDimension k e.functor dom).2.mpr inferInstance

universe u v w
variable {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Nonempty (SimpleClass M)]

/-- The action on the module category identifies the two centers.
The reversal of their braidings does not affect FP dimensions. -/
theorem DualModuleCategory.globalFPDim_center_of_exact (h : IsExactModuleAction C M)
    (hi : IsIndecomposableModuleCategory k C M) :
    letI := finiteTensorOfIndecomposable k h hi
    letI := CentralEnd.finiteTensor k C
    letI := CentralEnd.finiteTensor k (DualModuleCategory C M k)
    globalFPDim k (Center C) = globalFPDim k (Center (DualModuleCategory C M k)) := by
  let := finiteTensorOfIndecomposable k h hi
  let := CentralEnd.finiteTensor k C
  let := CentralEnd.finiteTensor k (DualModuleCategory C M k)
  let := reverseBraiding (Center (DualModuleCategory C M k))
  let e := centerEquivalenceOfFaithful k (isFaithfulModuleCategory_of_nonempty k C M)
  exact globalFPDim_equivalence k e.equiv

end CatLib
