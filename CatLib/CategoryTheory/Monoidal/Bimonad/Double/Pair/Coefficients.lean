/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:48:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Exchange
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coefficients

/-! # The exchange of a pair on universal coend coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : T.Algebra ⥤ T.Algebra}
local notation "U" => T.forget
local notation "F" => T.free
variable [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra]
set_option maxHeartbeats 550000
open Functor.OplaxMonoidal
variable (P : Centralizer (cross Q))

theorem omega_partial (X Y : C) :
    (T.map ((P X).part.app Y) ≫ (rightOperator (Q.obj (T.free.obj Y)) (P X).obj).f) ≫
      (cross Q).obj Y ◁ (omega P X).hom =
    δ T.toFunctor X Y ≫ (P (T.obj X)).part.app (T.obj Y) ≫ (Q.map (action (T.free.obj Y))).f ▷ (P (T.obj X)).obj := by
  have e : T.map (X ◁ T.η.app Y) ≫ (leftOperator X (T.free.obj Y)).f = δ T.toFunctor X Y :=
    left_comparison T Y X
  have h := T.map (X ◁ T.η.app Y) ≫= omega_spec P X (T.free.obj Y)
  erw [← assoc _ (leftOperator X (T.free.obj Y)).f,e,← assoc,← assoc,
    ← T.map_comp,base_free] at h
  exact h

theorem omega_coefficient (s : LeftAntipode T) (X Y : C) :
    T.map ((P X).part.coeff Y) ≫ (omega P X).hom =
      δ T.toFunctor (((cross Q).obj Y)ᘁ) (X ⊗ Y) ≫
        ((T.map (((Q.obj (T.free.obj Y)).a)ᘁ) ≫ s.app ((cross Q).obj Y) ≫ ((Q.map (action (T.free.obj Y))).f)ᘁ) ⊗ₘ δ T.toFunctor X Y) ≫
        (P (T.obj X)).part.coeff (T.obj Y) := by
  let M := Q.obj (T.free.obj Y)
  let D := Compatible.second M (s.compatible M)
  let d : ExactPairing M D := @Compatible.lift C _ _ T _ M (Compatible.second M (s.compatible M))
    (inferInstanceAs (ExactPairing M.A (M.Aᘁ))) (s.compatible M)
  have e : (rightOperator D (X ⊗ Y)).f ≫
      (tensorLeftHomEquiv (T.obj (X ⊗ Y)) ((cross Q).obj Y) (((cross Q).obj Y)ᘁ) (T.obj (P X).obj)).symm
        (T.map ((P X).part.app Y) ≫ (rightOperator M (P X).obj).f) =
      T.map ((P X).part.coeff Y) := transpose_operator M D ((P X).part.app Y)
  rw [← e,assoc,← uncurry_post]
  dsimp only [M]
  erw [omega_partial,tensorLeftHomEquiv_symm_naturality (δ T.toFunctor X Y),
    ← slide ((Q.map (action (T.free.obj Y))).f) ((P (T.obj X)).part.app (T.obj Y))]
  change (δ T.toFunctor _ _ ≫ (T.map (((Q.obj (T.free.obj Y)).a)ᘁ) ≫ s.app ((cross Q).obj Y)) ▷ T.obj (X ⊗ Y)) ≫
    ((cross Q).obj Y)ᘁ ◁ δ T.toFunctor X Y ≫ ((Q.map (action (T.free.obj Y))).f)ᘁ ▷ _ ≫ (P (T.obj X)).part.coeff (T.obj Y) = _
  rw [assoc,whisker_exchange_assoc,← comp_whiskerRight_assoc,assoc (T.map _),← tensorHom_def_assoc]
  rfl

end Pair
end CatLib.HopfDouble
