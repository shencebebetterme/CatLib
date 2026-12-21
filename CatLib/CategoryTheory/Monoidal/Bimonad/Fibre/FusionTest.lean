/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:39:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Detection
public import CatLib.CategoryTheory.Monoidal.Bimonad.LeftDescent

/-! # The four fusion tests at a generator -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C D : Type*} [Category* C] [Category* D]
open MonoidalCategory Functor.OplaxMonoidal
variable [MonoidalCategory C] (T : Monad C) [IsBimonad T]

def first (Y : C) :
    tensorRight (T.obj Y) ⋙ T.toFunctor ⟶ T.toFunctor ⋙ tensorRight (T.obj Y) where
  app X := leftFusion T X Y
  naturality X Z f := by
    change T.map (f ▷ T.obj Y) ≫ leftFusion T Z Y =
      leftFusion T X Y ≫ T.map f ▷ T.obj Y
    unfold leftFusion
    erw [← δ_natural_left_assoc,assoc,whisker_exchange]

def second (X : C) :
    T.toFunctor ⋙ tensorLeft X ⋙ T.toFunctor ⟶ T.toFunctor ⋙ tensorLeft (T.obj X) where
  app Y := leftFusion T X Y
  naturality _ _ f := (leftFamily T X).natural (T.free.map f)

variable [T.toFunctor.IsLeftAdjoint] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    [∀ X : C, (tensorRight X).IsLeftAdjoint] {P : C} (p : Detects P)
include p

omit [∀ X : C, (tensorRight X).IsLeftAdjoint] in
theorem at_left (X : C) :
    (∀ Y, IsIso (leftFusion T X Y)) ↔ IsIso (leftFusion T X P) := by
  refine ⟨fun h => h P,fun h Y => ?_⟩
  have := p.test (second T X) h
  exact inferInstanceAs (IsIso ((second T X).app Y))

theorem test_left : LeftFusionInvertible T ↔ IsIso (leftFusion T P P) := by
  refine ⟨fun h => h P P,fun h X => (at_left T p X).mpr ?_⟩
  have := p.test (first T P) h
  exact inferInstanceAs (IsIso ((first T P).app X))

theorem test_right : RightFusionInvertible T ↔ IsIso (rightFusion T P P) :=
  forall_comm.trans (@test_left C _ (tensorReversal C) T (cop T) _ ‹∀ X, (tensorRight X).IsLeftAdjoint›
    ‹∀ X, (tensorLeft X).IsLeftAdjoint› P p)

omit [∀ X : C, (tensorRight X).IsLeftAdjoint] in
theorem test_left_pre : LeftPreHopf T ↔ IsIso (leftFusion T (𝟙_ C) P) :=
  at_left T p _

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
theorem test_right_pre : RightPreHopf T ↔ IsIso (rightFusion T P (𝟙_ C)) :=
  rightPreHopf_iff.trans (@at_left C _ (tensorReversal C) T (cop T) _
    ‹∀ X, (tensorRight X).IsLeftAdjoint› P p _)

universe u
open ModuleEilenbergWatts
variable {A : Type u} [Ring A]

omit p in
/-- Proposition 7.2 in the bimonad presentation, with A the enveloping algebra. -/
theorem module_tests [MonoidalCategory (ModuleCat.{u} A)]
    (S : Monad (ModuleCat.{u} A)) [IsBimonad S] [S.toFunctor.IsLeftAdjoint]
    [∀ X : ModuleCat.{u} A, (tensorLeft X).IsLeftAdjoint]
    [∀ X : ModuleCat.{u} A, (tensorRight X).IsLeftAdjoint] :
    (LeftFusionInvertible S ↔ IsIso (leftFusion S (regular A) (regular A))) ∧
    (RightFusionInvertible S ↔ IsIso (rightFusion S (regular A) (regular A))) ∧
    (LeftPreHopf S ↔ IsIso (leftFusion S (𝟙_ _) (regular A))) ∧
    (RightPreHopf S ↔ IsIso (rightFusion S (regular A) (𝟙_ _))) :=
  ⟨test_left S (regular_detects A),test_right S (regular_detects A),
    test_left_pre S (regular_detects A),test_right_pre S (regular_detects A)⟩

end CatLib.Bimonad.Fibre
