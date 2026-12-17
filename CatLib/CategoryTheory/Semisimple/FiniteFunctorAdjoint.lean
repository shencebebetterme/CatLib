/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:55:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-! # Left adjoints from a finite semisimple source

For `F : C → D`, finite dimensions of the spaces `Hom_D(n,F(X))` suffice
to construct a left adjoint when `C` is finite semisimple. The target only
needs a preadditive linear structure. Apply finite representability to the
vector-valued functor `X ↦ Hom_D(n,F(X))`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
universe w v

/-- An additive functor on a semisimple abelian category preserves all finite limits
and colimits. No finiteness assumption on the set of simple classes is needed. -/
theorem exact_of_semisimple {C A : Type*} [Category* C] [Abelian C] [Category* A] [Abelian A]
    (ss : ∀ X : C, IsFiniteSemisimple X) (F : C ⥤ A) [F.Additive] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let (X : C) : Projective X := projective_of_semisimple ss X
  exact exact_of_all_projective F

variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [FiniteAbelianCategory k C] {D : Type*} [Category.{v} D] [Preadditive D] [Linear k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] (ss : ∀ X : C, IsFiniteSemisimple X)

include ss in
/-- For a finite semisimple source, `X ↦ Hom(n,F(X))` is corepresentable as
soon as its values are finite-dimensional, in arbitrary Hom universes. -/
theorem corepresentable (n : D) [∀ X, FiniteDimensional k (n ⟶ F.obj X)] :
    ∃ T : C, Nonempty ((F ⋙ coyoneda.obj (op n)).CorepresentableBy T) := by
  let V := F ⋙ (linearCoyoneda k D).obj (op n) ⋙ ModuleCat.uliftFunctor.{w} k
  let line := ModuleCat.of k (ULift.{v} k)
  let ev (X : C) : (line ⟶ V.obj X) ≃ₗ[k] (n ⟶ F.obj X) :=
    ModuleCat.homLinearEquiv.trans ((ULift.moduleEquiv.arrowCongr ULift.moduleEquiv).trans
      (LinearMap.ringLmapEquivSelf k k _))
  let (X : C) : FiniteDimensional k (line ⟶ V.obj X) := (ev X).symm.finiteDimensional
  let := (exact_of_semisimple ss V).1
  obtain ⟨T, ⟨h⟩⟩ := FiniteLeftAdjoint.corepresentable k V line
  refine ⟨T, ⟨{ homEquiv := fun {X} => h.homEquiv.trans (ev X).toEquiv
                homEquiv_comp := fun {X Y} g f => ?_ }⟩⟩
  change ev Y (h.homEquiv (f ≫ g)) = ev X (h.homEquiv f) ≫ F.map g
  rw [h.homEquiv_comp]
  rfl

include ss in
/-- An additive linear functor out of finite semisimple `C` has a left
adjoint if every `Hom_D(n,F(X))` is finite-dimensional. -/
theorem isRightAdjoint [∀ (n : D) (X : C), FiniteDimensional k (n ⟶ F.obj X)] : F.IsRightAdjoint := by
  apply Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  funext n
  apply propext
  obtain ⟨T, ⟨h⟩⟩ := corepresentable k F ss n
  exact ⟨fun _ => trivial, fun _ => h.isCorepresentable⟩
end CatLib.Semisimple
