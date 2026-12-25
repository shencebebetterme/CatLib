/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:03:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Coordinates
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Unary cofaces on the actual functor

The middle face transports along the tensorator and the two outside
faces tensor the natural transformation with the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
variable (F : C ⥤ D) [F.Monoidal] (s : End F)

/-- The three cofaces on endomorphisms. -/
def leftEnd : End (two (ofMonoidal D) F) :=
  .of (CategoryTheory.Functor.whiskerRight (NatTrans.prod (𝟙 F) s.asHom) (pair _))

def rightEnd : End (two (ofMonoidal D) F) :=
  .of (CategoryTheory.Functor.whiskerRight (NatTrans.prod s.asHom (𝟙 F)) (pair _))

def middleEnd : End (two (ofMonoidal D) F) :=
  .of ((constraint (comparison (inferInstance : F.Monoidal))).hom ≫
    CategoryTheory.Functor.whiskerLeft (pair (ofMonoidal C)) s.asHom ≫
      (constraint (comparison (inferInstance : F.Monoidal))).inv)

omit [MonoidalCategory C] [F.Monoidal] in
theorem left (U V : C) :
    (leftEnd F s).asHom.app (U,V) = F.obj U ◁ (s.asHom.app V) :=
  id_tensorHom _ _

omit [MonoidalCategory C] [F.Monoidal] in
theorem right (U V : C) :
    (rightEnd F s).asHom.app (U,V) = (s.asHom.app U) ▷ F.obj V :=
  tensorHom_id _ _

open CategoryTheory.Functor.Monoidal in
theorem middle (U V : C) :
    (middleEnd F s).asHom.app (U,V) =
      (μIso F U V).hom ≫ s.asHom.app (U ⊗ V) ≫ (μIso F U V).inv := rfl

omit [MonoidalCategory D] [F.Monoidal] in
theorem unary_app (X : Strings C 1) :
    (oneEnd F s).asHom.app X = s.asHom.app (X.edge (bot_le : (⊥ : Fin 2) ≤ ⊤)) := by
  change (𝟙 _ ≫ s.asHom.app _ ≫ 𝟙 _) = _
  rw [id_comp, comp_id]
  rfl

theorem unary_zero :
    act (δ (n := 1) 0).toOrderHom (oneEnd F s) = twoEnd F (leftEnd F s) := by
  apply (transportEnd_eq _ _ _ _).mpr
  intro X
  rw [act_app, unary_app]
  let a := (show (0 : Fin 3) ≤ 1 by decide)
  let b := (show (1 : Fin 3) ≤ 2 by decide)
  let Y := image F X
  change (Y.mul a b).hom ≫ Y.extend a b (le_refl 2) (s.asHom.app (X.edge b)) =
    (leftEnd F s).asHom.app (X.edge a, X.edge b) ≫ (Y.mul a b).hom
  rw [extend, append_self, mul_prepend, left]
  rfl

theorem unary_two :
    act (δ (n := 1) 2).toOrderHom (oneEnd F s) = twoEnd F (rightEnd F s) := by
  apply (transportEnd_eq _ _ _ _).mpr
  intro X
  rw [act_app, unary_app]
  let a := (show (0 : Fin 3) ≤ 1 by decide)
  let b := (show (1 : Fin 3) ≤ 2 by decide)
  let Y := image F X
  change (Y.mul a b).hom ≫ Y.extend (le_refl 0) a b (s.asHom.app (X.edge a)) =
    (rightEnd F s).asHom.app (X.edge a, X.edge b) ≫ (Y.mul a b).hom
  rw [extend, prepend_self, mul_append, right]
  rfl

open CategoryTheory.Functor.Monoidal in
theorem unary_one :
    act (δ (n := 1) 1).toOrderHom (oneEnd F s) = twoEnd F (middleEnd F s) := by
  apply (transportEnd_eq _ _ _ _).mpr
  intro X
  rw [act_app, unary_app]
  let a := (show (0 : Fin 3) ≤ 1 by decide)
  let b := (show (1 : Fin 3) ≤ 2 by decide)
  let Y := image F X
  change (Y.mul a b).hom ≫ Y.extend (le_refl 0) (a.trans b) (le_refl 2)
      (s.asHom.app (X.edge (a.trans b))) =
    (middleEnd F s).asHom.app (X.edge a, X.edge b) ≫ (Y.mul a b).hom
  rw [extend_self, middle]
  change ((μIso F _ _).hom ≫ F.map (X.mul a b).hom) ≫ _ =
    _ ≫ (μIso F _ _).hom ≫ F.map (X.mul a b).hom
  simp only [Category.assoc, s.asHom.naturality, Iso.inv_hom_id_assoc]

end Low

end CatLib.TensorNerve
