/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:55:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Law
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Comonoidal

/-! # Opmonoidality of the canonical distributive law -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]

open Functor.OplaxMonoidal

section
variable {Z : Monad C} [IsBimonad Z] (z : Lifting T T Z.toFunctor)

theorem opmonoidal_of_linear
    (h : ∀ M N : T.Algebra,
      T.map (δ Z.toFunctor M.A N.A) ≫ δ T.toFunctor (Z.obj M.A) (Z.obj N.A) ≫
        ((z.cell.app M.A ≫ Z.map M.a) ⊗ₘ (z.cell.app N.A ≫ Z.map N.a)) =
      z.cell.app (M.A ⊗ N.A) ≫ Z.map (δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a)) ≫
        δ Z.toFunctor M.A N.A) (X Y : C) :
    T.map (δ Z.toFunctor X Y) ≫ δ T.toFunctor (Z.obj X) (Z.obj Y) ≫
        (z.cell.app X ⊗ₘ z.cell.app Y) =
      z.cell.app (X ⊗ Y) ≫ Z.map (δ T.toFunctor X Y) ≫ δ Z.toFunctor (T.obj X) (T.obj Y) := by
  have k : T.map (δ Z.toFunctor (T.obj X) (T.obj Y)) ≫
        δ T.toFunctor (Z.obj (T.obj X)) (Z.obj (T.obj Y)) ≫
        ((z.cell.app (T.obj X) ≫ Z.map (T.μ.app X)) ⊗ₘ (z.cell.app (T.obj Y) ≫ Z.map (T.μ.app Y))) =
      z.cell.app (T.obj X ⊗ T.obj Y) ≫
        Z.map (δ T.toFunctor (T.obj X) (T.obj Y) ≫ (T.μ.app X ⊗ₘ T.μ.app Y)) ≫
        δ Z.toFunctor (T.obj X) (T.obj Y) := h (T.free.obj X) (T.free.obj Y)
  have e := T.map (Z.map (T.η.app X ⊗ₘ T.η.app Y)) ≫= k
  erw [← T.map_comp_assoc,← δ_natural Z.toFunctor,T.map_comp,assoc,
    ← δ_natural_assoc T.toFunctor,tensorHom_comp_tensorHom,z.free_cell X,z.free_cell Y,
    z.natural_assoc,← Z.map_comp_assoc,← δ_natural_assoc T.toFunctor,
    tensorHom_comp_tensorHom,T.right_unit,T.right_unit] at e
  simpa using e

theorem opunit_of_linear
    (h : T.map (η Z.toFunctor) ≫ η T.toFunctor =
      z.cell.app (𝟙_ C) ≫ Z.map (η T.toFunctor) ≫ η Z.toFunctor) :
    η (Z.toFunctor ⋙ T.toFunctor) = z.cell.app (𝟙_ C) ≫ η (T.toFunctor ⋙ Z.toFunctor) := h

end

namespace Relative
variable (P : Relative T.forget) [RigidCategory C] [RigidCategory T.Algebra]

theorem law_tensor (X Y : C) :
    P.law.cell.app (X ⊗ Y) ≫ δ (T.toFunctor ⋙ P.monad.toFunctor) X Y =
      δ (P.monad.toFunctor ⋙ T.toFunctor) X Y ≫ (P.law.cell.app X ⊗ₘ P.law.cell.app Y) := by
  rw [comp_δ,comp_δ,assoc]
  exact (opmonoidal_of_linear (Z := P.monad) P.law.toLifting P.delta_linear X Y).symm

theorem law_one :
    P.law.cell.app (𝟙_ C) ≫ η (T.toFunctor ⋙ P.monad.toFunctor) =
      η (P.monad.toFunctor ⋙ T.toFunctor) := P.eta_linear.symm

end Relative
end CatLib.HopfDouble
