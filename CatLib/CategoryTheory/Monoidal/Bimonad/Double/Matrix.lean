/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:56:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OpmonoidalLaw

/-! # The R-matrix of the double on the base category -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]
open Limits
namespace Relative
variable (P : Relative T.forget) [RigidCategory C] [RigidCategory T.Algebra]

open scoped Centralizer
open Functor.LaxMonoidal

theorem braid_comparison (V W : Center T.Algebra) :
    ((comparisonBraiding P.doubleAdjunction).braiding
      (P.centerEquivalence.functor.obj V) (P.centerEquivalence.functor.obj W)).hom.f =
        (V.2.β W.1).hom.f := by
  let K := Monad.comparison P.doubleAdjunction
  let := comparisonBraiding P.doubleAdjunction
  let : K.asEquivalence.functor.Monoidal := comparisonMonoidal P.doubleAdjunction
  let : K.Braided := forward_braided K.asEquivalence
  have e := congrArg P.double.forget.map (Functor.LaxBraided.braided (F := K) V W)
  change (𝟙 _ ≫ 𝟙 _) ≫ (V.2.β W.1).hom.f =
    ((β_ (K.obj V) (K.obj W)).hom.f) ≫ 𝟙 _ ≫ 𝟙 _ at e
  simp only [comp_id,id_comp] at e
  exact e.symm

theorem matrix_free (X Y : C) :
    P.matrix.R.app X Y = (P.double.η.app X ⊗ₘ P.double.η.app Y) ≫
      P.crossing (T.obj X) (P.upstairs.obj (T.free.obj Y)) := by
  let F := T.free ⋙ P.lifted.free
  have e := P.braid_comparison (F.obj X) (F.obj Y)
  exact congrArg ((P.double.η.app X ⊗ₘ P.double.η.app Y) ≫ ·)
    (e.trans (P.upstairs_crossing (T.free.obj X) (P.upstairs.obj (T.free.obj Y))))

theorem matrix_relative (X Y : C) :
    P.matrix.R.app X Y = (X ◁ T.η.app Y ≫ (P X).part.app (T.free.obj Y)) ≫
      (P.unit (T.obj Y) ⊗ₘ P.map (T.η.app X)) := by
  have e : (P (T.obj X)).obj ◁ P.unit (T.obj Y) ≫
      P.crossing (T.obj X) (P.upstairs.obj (T.free.obj Y)) =
    P.crossing (T.obj X) (T.free.obj Y) ≫ P.unit (T.obj Y) ▷ (P (T.obj X)).obj :=
      P.crossing_natural (T.obj X) (P.lifted.rel.unit (T.free.obj Y))
  have n : (P X).part.app (T.free.obj Y) ≫ T.obj Y ◁ P.map (T.η.app X) =
      T.η.app X ▷ T.obj Y ≫ (P (T.obj X)).part.app (T.free.obj Y) := P.natural _ _
  erw [P.matrix_free,P.double_unit,P.double_unit,tensorHom_def,whiskerLeft_comp,assoc,assoc,e,
    tensorHom_def',assoc,← assoc _ (T.obj Y ◁ _),n,comp_whiskerRight,assoc]
  erw [← whisker_exchange_assoc,← whisker_exchange_assoc,P.unit_crossing_assoc (T.obj X) (T.free.obj Y),assoc]
  rfl

end Relative
open scoped Centralizer

theorem matrix_formula [RigidCategory C] [RigidCategory T.Algebra]
    (Q : Centralizer T.toFunctor) (X Y : C) :
    (relative Q).matrix.R.app X Y =
      (Q X).part.app Y ≫ ((relative Q).unit (T.obj Y) ⊗ₘ (relative Q).map (T.η.app X)) := by
  rw [Relative.matrix_relative,relative_free]

end CatLib.HopfDouble
