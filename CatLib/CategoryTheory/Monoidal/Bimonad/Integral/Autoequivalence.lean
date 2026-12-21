/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:43:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Values
public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Ribbon

/-! # Universal integrals taking values in equivalences -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

variable (T)

theorem post_right {X Y Z : C} (f : Y ⟶ Z) (g : T.obj X ⟶ Y) (h : IsRight T g) :
    IsRight T (g ≫ f) := by
  unfold IsRight at *
  rw [comp_whiskerRight,← assoc,h,assoc,assoc,trivial_natural]

theorem post_left {X Y Z : C} (f : Y ⟶ Z) (g : T.obj X ⟶ Y) (h : IsLeft T g) :
    IsLeft T (g ≫ f) :=
  @post_right C _ (tensorReversal C) T (cop T) X Y Z f g h

variable [RigidCategory C] [(RightModule.free T).IsEquivalence]
    [(LeftModule.free T).IsEquivalence]

def anti [RigidCategory T.Algebra] : C ≌ Cᵒᵖ :=
  (RightModule.free T).asEquivalence.trans <|
    (equivalenceR T).trans (LeftModule.free T).asEquivalence.symm.op

variable (l : LeftAntipode T) (r : RightAntipode T)

theorem universalR :
    letI := preferred l r
    ∃ v : T.toFunctor ⟶ (valueR (anti T)).functor, Universal (Right T) v := by
  let := preferred l r
  let M (X : C) := transposeR ((RightModule.free T).obj X)
  let i (X : C) := (LeftModule.inclusion T).app (M X)
  let t (X : C) := LeftModule.inverse_limit T (M X)
  let d : ∀ X, Solution (IsRight T (X := X)) := fun X =>
    ofFork (rightEquiv C) (fun f => test_right T f) (t X)
  refine ofNatural (T := T.toFunctor) (Q := fun X => IsRight T (X := X)) d
    (fun X => rfl) ?_ (fun X => converted_epi (rightEquiv C) (t X)) (pre_right T) ?_
  · intro X Y f
    rw [eqToHom_refl,eqToHom_refl,comp_id,id_comp]
    let g : M Y ⟶ M X := ((dualR T).map ((RightModule.free T).map f)).unop
    exact converted_natural (rightEquiv C) (i := i X) (j := i Y) (T.map f)
      ((LeftModule.free T).inv.map g) ((LeftModule.inclusion T).naturality g).symm
  · intro X Y Z f g h
    exact post_right T f g h

theorem universalL :
    letI := preferred l r
    ∃ v : T.toFunctor ⟶ (valueL (anti T)).functor, Universal (Left T) v := by
  let := preferred l r
  let M (X : C) := transposeL ((LeftModule.free T).obj X)
  let i (X : C) := (RightModule.inclusion T).app (M X)
  let t (X : C) := RightModule.inverse_limit T (M X)
  let d : ∀ X, Solution (IsLeft T (X := X)) := fun X =>
    ofFork (leftEquiv C) (fun f => test_left T f) (t X)
  refine ofNatural (T := T.toFunctor) (Q := fun X => IsLeft T (X := X)) d
    (fun X => rfl) ?_ (fun X => converted_epi (leftEquiv C) (t X)) (pre_left T) ?_
  · intro X Y f
    rw [eqToHom_refl,eqToHom_refl,comp_id,id_comp]
    let g : M Y ⟶ M X := ((dualL T).map ((LeftModule.free T).map f)).unop
    exact converted_natural (leftEquiv C) (i := i X) (j := i Y) (T.map f)
      ((RightModule.free T).inv.map g) ((RightModule.inclusion T).naturality g).symm
  · intro X Y Z f g h
    exact post_left T f g h

end CatLib.Bimonad.Integral
