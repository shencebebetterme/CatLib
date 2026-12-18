/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:21:32 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Kernel
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint

/-! # Representing maps from the tensor unit using a finite kernel -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TensorExactSequence
variable (k : Type*) [Field k] {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)

include s

/-- If the kernel is finite, its fiber functor has a left adjoint at the
unit. Evaluating through the largest trivial subobject extends this
representation to the entire middle category. -/
theorem representsUnit :
    ∃ (P : B) (u : 𝟙_ D ⟶ F.obj (i.obj P)), ∀ X : C,
      Function.Bijective (fun g : i.obj P ⟶ X => u ≫ F.map g) := by
  let := TensorFunctor.limits k (F := F)
  let := TensorFunctor.limits k (F := i)
  let := s.full
  let := FiniteLeftAdjoint.isRightAdjoint k (i ⋙ F)
  let a := Adjunction.ofIsRightAdjoint (i ⋙ F)
  let P := (i ⋙ F).leftAdjoint.obj (𝟙_ D)
  let u : 𝟙_ D ⟶ F.obj (i.obj P) := a.unit.app (𝟙_ D)
  refine ⟨P,u,fun X => ?_⟩
  obtain ⟨A,j,m,n,lift⟩ := s.lift X
  have eq (g : P ⟶ A) : u ≫ F.map (i.map g ≫ j) =
      a.homEquiv _ _ g ≫ F.map j := by
    rw [F.map_comp, ← Category.assoc]
    rfl
  have factor (f : i.obj P ⟶ X) : ∃ g : P ⟶ A, i.map g ≫ j = f := by
    obtain ⟨b,hb⟩ := (s.trivial P).factor (F.map j) lift (F.map f)
    have z : f ≫ cokernel.π j = 0 := by
      apply F.map_injective
      rw [F.map_comp,← hb,Category.assoc,← F.map_comp,cokernel.condition,F.map_zero,comp_zero,F.map_zero]
    exact ⟨i.preimage (Abelian.monoLift j f z),by rw [Functor.map_preimage,Abelian.monoLift_comp]⟩
  constructor
  · intro f g h
    obtain ⟨v,rfl⟩ := factor f
    obtain ⟨w,rfl⟩ := factor g
    change u ≫ F.map _ = u ≫ F.map _ at h
    rw [eq,eq] at h
    rw [(a.homEquiv _ _).injective ((cancel_mono (F.map j)).mp h)]
  · intro t
    obtain ⟨v,rfl⟩ := lift t
    exact ⟨i.map ((a.homEquiv _ _).symm v) ≫ j, by dsimp only; rw [eq,Equiv.apply_symm_apply]⟩

end TensorExactSequence
end CatLib
