/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:39:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.AntiMultiplicative
public import CatLib.CategoryTheory.Monoidal.Bimonad.TensorMates
public import CatLib.CategoryTheory.Monoidal.Bimonad.TensorPairing

/-! # The tensor and counit laws of antipodes -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {T : Monad C} [IsBimonad T]

theorem extend_unit (T : Monad C) [IsBimonad T] (X Y : C) :
    T.map (T.η.app X ⊗ₘ T.η.app Y) ≫ (T.free.obj X ⊗ T.free.obj Y).a = δ T.toFunctor X Y := by
  change _ ≫ δ T.toFunctor _ _ ≫ (T.μ.app X ⊗ₘ T.μ.app Y) = _
  rw [← δ_natural_assoc,tensorHom_comp_tensorHom,T.right_unit,T.right_unit]
  simp

namespace LeftAntipode
variable [RightRigidCategory C] (s : LeftAntipode T)

theorem counit :
    T.map (@rightAdjointMate C _ _ (T.obj (𝟙_ C)) (𝟙_ C) _ hasRightDualUnit (η T.toFunctor)) ≫
      s.app (𝟙_ C) = η T.toFunctor ≫
        (rightDualIso exactPairingUnit (RightRigidCategory.rightDual (𝟙_ C)).exact).hom := by
  have e := @freeMate C _ _ T _ _ s (𝟙_ T.Algebra) hasRightDualUnit (η T.toFunctor)
    (compatible_unit T) (𝟙_ C) (𝟙 _)
  have w : T.map (𝟙 (𝟙_ C)) ≫ (𝟙_ T.Algebra).a = η T.toFunctor := by
    change T.map (𝟙 (𝟙_ C)) ≫ η T.toFunctor = _
    rw [T.toFunctor.map_id,Category.id_comp]
  rw [w] at e
  exact e

theorem tensor (X Y : C) :
    T.map (@rightAdjointMate C _ _ (T.obj (X ⊗ Y)) (T.obj X ⊗ T.obj Y) _
      hasRightDualTensor (δ T.toFunctor X Y)) ≫ s.app (X ⊗ Y) =
    δ T.toFunctor ((T.obj Y)ᘁ) ((T.obj X)ᘁ) ≫ (s.app Y ⊗ₘ s.app X) ≫
      (rightDualTensorIso X Y).inv := by
  let M := T.free.obj X
  let N := T.free.obj Y
  let D := Compatible.second M (s.compatible M)
  let E := Compatible.second N (s.compatible N)
  have h := @compatible_tensor C _ _ T _ M D N E
    (RightRigidCategory.rightDual M.A).exact (RightRigidCategory.rightDual N.A).exact
    (s.compatible M) (s.compatible N)
  let i : X ⟶ T.obj X := T.η.app X
  let j : Y ⟶ T.obj Y := T.η.app Y
  have e := @freeMate C _ _ T _ _ s (M ⊗ N) hasRightDualTensor _ h (X ⊗ Y) (i ⊗ₘ j)
  have w : T.map (i ⊗ₘ j) ≫ (M ⊗ N).a = δ T.toFunctor X Y := extend_unit T X Y
  rw [w,intoTensor_right,Category.assoc] at e
  rw [← s.recover Y,← s.recover X,← tensorHom_comp_tensorHom,Category.assoc]
  exact e

end LeftAntipode

namespace RightAntipode
variable [LeftRigidCategory C] (s : RightAntipode T)

theorem counit :
    T.map (@leftAdjointMate C _ _ (T.obj (𝟙_ C)) (𝟙_ C) _ hasLeftDualUnit (η T.toFunctor)) ≫
      s.app (𝟙_ C) = η T.toFunctor ≫
        (leftDualIso exactPairingUnit (LeftRigidCategory.leftDual (𝟙_ C)).exact).hom := by
  have e := @freeMate C _ _ T _ _ s (𝟙_ T.Algebra) hasLeftDualUnit (η T.toFunctor)
    (compatible_unit T) (𝟙_ C) (𝟙 _)
  have w : T.map (𝟙 (𝟙_ C)) ≫ (𝟙_ T.Algebra).a = η T.toFunctor := by
    change T.map (𝟙 (𝟙_ C)) ≫ η T.toFunctor = _
    rw [T.toFunctor.map_id,Category.id_comp]
  rw [w] at e
  exact e

theorem tensor (X Y : C) :
    T.map (@leftAdjointMate C _ _ (T.obj (X ⊗ Y)) (T.obj X ⊗ T.obj Y) _
      hasLeftDualTensor (δ T.toFunctor X Y)) ≫ s.app (X ⊗ Y) =
    δ T.toFunctor (ᘁ(T.obj Y)) (ᘁ(T.obj X)) ≫ (s.app Y ⊗ₘ s.app X) ≫
      (leftDualTensorIso X Y).inv := by
  let M := T.free.obj X
  let N := T.free.obj Y
  let D := Compatible.first M (s.compatible M)
  let E := Compatible.first N (s.compatible N)
  have h := @compatible_tensor C _ _ T _ E N D M
    (LeftRigidCategory.leftDual N.A).exact (LeftRigidCategory.leftDual M.A).exact
    (s.compatible N) (s.compatible M)
  let i : X ⟶ T.obj X := T.η.app X
  let j : Y ⟶ T.obj Y := T.η.app Y
  have e := @freeMate C _ _ T _ _ s (M ⊗ N) hasLeftDualTensor _ h (X ⊗ Y) (i ⊗ₘ j)
  have w : T.map (i ⊗ₘ j) ≫ (M ⊗ N).a = δ T.toFunctor X Y := extend_unit T X Y
  rw [w,intoTensor_left,Category.assoc] at e
  rw [← s.recover Y,← s.recover X,← tensorHom_comp_tensorHom,Category.assoc]
  exact e

end RightAntipode

end CatLib.Bimonad
