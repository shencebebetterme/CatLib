/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:52:28 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.StableImage
public import CatLib.TensorCategory.RelativeSequence.TargetExactness

/-! # Recovering the kernel action from the unit slice -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] {A B C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M]
    [Abelian N] [Linear k N]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

theorem slice_full : (slice T).Full :=
  ⟨fun {x y} a => ⟨(sliceHom T x y).symm a,by
    rw [← sliceHom_apply,LinearEquiv.apply_symm_apply]⟩⟩

theorem slice_faithful : (slice T).Faithful :=
  ⟨fun {x y} f g eq => (sliceHom T x y).injective (by
    rw [sliceHom_apply,sliceHom_apply,eq])⟩

attribute [local instance] slice_full slice_faithful

variable [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (ker : ∀ X, i.essImage X ↔ kernel B T X)

omit [i.Additive] [IsTensorFunctor k i] [LinearModuleCategory B N k] in
include ker in
theorem stable :
    letI := RestrictAction.action i N
    StableImage.Stable A (slice T) := by
  let := RestrictAction.action i N
  exact fun X => (ker (i.obj X)).mp (i.obj_mem_essImage X)

@[instance_reducible] def kernelAction : MonoidalLeftAction A M := by
  let := RestrictAction.action i N
  exact StableImage.action (stable i T ker)

@[instance_reducible] def kernelSlice :
    letI := kernelAction i T ker
    letI := RestrictAction.action i N
    (slice T).LeftLinear A := by
  let := RestrictAction.action i N
  exact StableImage.inclusion (stable i T ker)

theorem kernelLinear [LocallyFinite k M] :
    letI := kernelAction i T ker
    LinearModuleCategory A M k := by
  let := RestrictAction.action i N
  let := RestrictAction.linearOfTensorFunctor i N k
  let : (slice T).Linear k := (T.tensor.property.2 _).2
  let : (slice T).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.tensor.property.2 _).1
  exact StableImage.linear (stable i T ker) k

end CatLib.RelativeSequence
