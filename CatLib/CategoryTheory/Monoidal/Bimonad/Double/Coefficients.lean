/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:03:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coend
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Exchange
public import CatLib.CategoryTheory.Monoidal.Bimonad.LeftAntipode

/-! # The canonical distributive law on coend coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]

open Functor.OplaxMonoidal
variable [RightRigidCategory C] [RigidCategory T.Algebra]
    (Q : Centralizer T.toFunctor)

theorem omega_partial (X Y : C) :
    (T.map ((Q X).part.app Y) ≫ (rightOperator (T.free.obj Y) (Q X).obj).f) ≫
      T.obj Y ◁ ((relative Q).omega X).hom =
    δ T.toFunctor X Y ≫ (Q (T.obj X)).part.app (T.obj Y) ≫ T.μ.app Y ▷ (Q (T.obj X)).obj := by
  have e : T.map (X ◁ T.η.app Y) ≫ (leftOperator X (T.free.obj Y)).f = δ T.toFunctor X Y :=
    left_comparison T Y X
  have h := T.map (X ◁ T.η.app Y) ≫= (relative Q).omega_spec X (T.free.obj Y)
  erw [← assoc _ (leftOperator X (T.free.obj Y)).f,e,Relative.image,← assoc,← assoc,
    ← T.map_comp,relative_free] at h
  exact h

theorem omega_coefficient (s : LeftAntipode T) (X Y : C) :
    T.map ((Q X).part.coeff Y) ≫ ((relative Q).omega X).hom =
      δ T.toFunctor ((T.obj Y)ᘁ) (X ⊗ Y) ≫
        ((T.map ((T.μ.app Y)ᘁ) ≫ s.app (T.obj Y) ≫ (T.μ.app Y)ᘁ) ⊗ₘ δ T.toFunctor X Y) ≫
        (Q (T.obj X)).part.coeff (T.obj Y) := by
  let M := T.free.obj Y
  let D := Compatible.second M (s.compatible M)
  let d : ExactPairing M D := @Compatible.lift C _ _ T _ M (Compatible.second M (s.compatible M))
    (inferInstanceAs (ExactPairing M.A (M.Aᘁ))) (s.compatible M)
  have e : (rightOperator D (X ⊗ Y)).f ≫
      (tensorLeftHomEquiv (T.obj (X ⊗ Y)) (T.obj Y) ((T.obj Y)ᘁ) (T.obj (Q X).obj)).symm
        (T.map ((Q X).part.app Y) ≫ (rightOperator M (Q X).obj).f) =
      T.map ((Q X).part.coeff Y) := transpose_operator M D ((Q X).part.app Y)
  rw [← e,assoc,← uncurry_post]
  dsimp only [M]
  erw [omega_partial,tensorLeftHomEquiv_symm_naturality (δ T.toFunctor X Y),
    ← slide (T.μ.app Y) ((Q (T.obj X)).part.app (T.obj Y))]
  change (δ T.toFunctor _ _ ≫ (T.map ((T.μ.app Y)ᘁ) ≫ s.app (T.obj Y)) ▷ T.obj (X ⊗ Y)) ≫
    (T.obj Y)ᘁ ◁ δ T.toFunctor X Y ≫ (T.μ.app Y)ᘁ ▷ _ ≫ (Q (T.obj X)).part.coeff (T.obj Y) = _
  rw [assoc,whisker_exchange_assoc,← comp_whiskerRight_assoc,assoc (T.map _),← tensorHom_def_assoc]

end CatLib.HopfDouble
