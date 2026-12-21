/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:18:15 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Finite
public import CatLib.TensorCategory.RightExactTensorFunctor
public import CatLib.TensorCategory.ExactSequence.Monadicity
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint

/-! # Reconstruction from an exact tensor functor to a locally Hom-finite target -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

variable (k : Type u) [Field k] {C D : Type*} [Category.{u} C] [Category.{u} D]
    [FiniteTensorCategory k C] [Abelian D] [Linear k D] [MonoidalCategory D]
    (U : C ⥤ D) [U.Additive] [U.Linear k] [U.Monoidal]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]

include k in
omit [Linear k D] [U.Linear k] in
theorem faithful (nz : ¬ IsZero (𝟙_ D)) : U.Faithful := by
  let := RingCategory.simpleUnit k (C := C)
  apply faithful_of_detects_zero U
  intro X z
  by_contra hx
  let := (coevaluation_mono_evaluation_epi X (Xᘁ : C) (fun eq => hx ((IsZero.iff_id_eq_zero X).2 eq))).2
  have zt : IsZero (U.obj ((Xᘁ) ⊗ X)) := by
    rw [IsZero.iff_id_eq_zero,← U.map_id,← U.map_zero]
    apply (cancel_epi (Functor.LaxMonoidal.μ U (Xᘁ) X)).mp
    have e (f : X ⟶ X) : Functor.LaxMonoidal.μ U (Xᘁ) X ≫ U.map ((Xᘁ) ◁ f) =
        U.obj (Xᘁ) ◁ U.map f ≫ Functor.LaxMonoidal.μ U (Xᘁ) X :=
      (Functor.LaxMonoidal.μ_natural_right U (Xᘁ) f).symm
    have h := (e (𝟙 X)).trans ((congrArg (fun g => U.obj (Xᘁ) ◁ g ≫
      Functor.LaxMonoidal.μ U (Xᘁ) X) (z.eq_of_src (U.map (𝟙 X)) (U.map 0))).trans (e 0).symm)
    simpa only [whiskerLeft_id,MonoidalPreadditive.whiskerLeft_zero] using h
  exact nz ((IsZero.of_epi (U.map (ε_ X (Xᘁ))) zt).of_iso (Functor.Monoidal.εIso U))

variable [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]

include k in
omit [MonoidalCategory D] [U.Monoidal] [PreservesFiniteColimits U] in
theorem adjoint : U.IsRightAdjoint := by
  apply Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  funext n
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨M, ⟨rep⟩⟩ := FiniteLeftAdjoint.corepresentable k U n
  exact rep.isCorepresentable

def Reconstructs {L : D ⥤ C} (a : L ⊣ U) : Prop :=
  letI := a.leftAdjointOplaxMonoidal
  letI := TensorFunctor.additiveMonad a
  letI := TensorFunctor.linearMonad a k
  LeftFusionInvertible a.toMonad ∧ RightFusionInvertible a.toMonad ∧
  (Monad.comparison a).IsEquivalence ∧ (Monad.comparison a).Linear k ∧
  Nonempty (Monad.comparison a).Monoidal ∧
  ∀ M : a.toMonad.Algebra, ∃ X, Nonempty (M.A ≅ U.obj X)

omit [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] in
theorem reconstructs (nz : ¬ IsZero (𝟙_ D)) {L : D ⥤ C} (a : L ⊣ U) :
    Reconstructs k U a := by
  let := faithful k U nz
  let := a.leftAdjointOplaxMonoidal
  let := TensorFunctor.additiveMonad a
  let := TensorFunctor.linearMonad a k
  let := TensorFunctor.monadic a
  refine ⟨left a,right a,inferInstance,TensorFunctor.linearComparison a k,⟨comparisonMonoidal a⟩,?_⟩
  intro M
  exact ⟨_,⟨a.toMonad.forget.mapIso ((Monad.comparison a).objObjPreimageIso M).symm⟩⟩

end CatLib.Bimonad.Fibre
