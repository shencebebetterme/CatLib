/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:42:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Centralizable
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Exchange
public import CatLib.CategoryTheory.MonadLiftAction

/-! # The canonical exchange of a pair -/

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
variable (P : Centralizer (cross Q))

def actions : Lifting.Action T T P.functor where
  act M := ((lifted P) M).obj.a
  unit M := ((lifted P) M).obj.unit
  mul M := ((lifted P) M).obj.assoc
  natural {M N} f := by
    have e := ((lifted P).map f).h
    rw [lifted_map] at e
    exact e

def omega (X : C) : T.obj (P X).obj ≅ (P (T.obj X)).obj :=
  (preserve (base (P X))).iso ((base (P (T.obj X))).pre (asIso (Relative.operator T X)))

@[reassoc]
theorem omega_spec (X : C) (M : T.Algebra) :
    (T.map ((base (P X)).part.app M) ≫ (rightOperator (Q.obj M) (P X).obj).f) ≫
      (Q.obj M).A ◁ (omega P X).hom =
      (leftOperator X M).f ≫ (base (P (T.obj X))).part.app M :=
  (preserve (base (P X))).fac
    (((base (P (T.obj X))).pre (asIso (Relative.operator T X))).part) M

omit [RightRigidCategory C] [RigidCategory T.Algebra] [IsBimonad T] in
@[reassoc]
theorem base_natural {X Y : C} (f : X ⟶ Y) (M : T.Algebra) :
    (base (P X)).part.app M ≫ (Q.obj M).A ◁ P.map f =
      f ▷ M.A ≫ (base (P Y)).part.app M := by
  change (_ ≫ (Q.map (action M)).f ▷ _) ≫ _ = _ ≫ (_ ≫ _)
  erw [assoc,← whisker_exchange,P.natural_assoc f M.A]

theorem cell_eq (X : C) : (actions P).cell.app X = (omega P X).hom := by
  apply (preserve (base (P X))).hom_ext
  intro M
  have n : T.map ((Q.obj M).A ◁ P.map (T.η.app X)) ≫
        (rightOperator (Q.obj M) (P (T.obj X)).obj).f =
      (rightOperator (Q.obj M) (P X).obj).f ≫ (Q.obj M).A ◁ T.map (P.map (T.η.app X)) :=
    (rightLift T (Q.obj M)).natural _
  have h := structureMap_spec (A := tensorLeft (T.free.obj X)) (B := Q) (base (P (T.obj X))) M
  change (T.map ((base (P (T.obj X))).part.app M) ≫ (rightOperator (Q.obj M) _).f) ≫
    (Q.obj M).A ◁ ((lifted P) (T.free.obj X)).obj.a = _ at h
  rw [assoc] at h
  change (T.map ((base (P X)).part.app M) ≫ (rightOperator (Q.obj M) (P X).obj).f) ≫
      (Q.obj M).A ◁ (T.map (P.map (T.η.app X)) ≫ ((lifted P) (T.free.obj X)).obj.a) =
    _ ≫ (Q.obj M).A ◁ (omega P X).hom
  erw [omega_spec,whiskerLeft_comp,assoc,← assoc (rightOperator _ _).f,← n,assoc,
    ← T.map_comp_assoc,base_natural,T.map_comp,assoc,h]
  change T.map _ ≫ (Functor.OplaxMonoidal.δ T.toFunctor _ _ ≫
    (T.μ.app X ⊗ₘ M.a)) ≫ _ = _
  erw [assoc,← Functor.OplaxMonoidal.δ_natural_left_assoc T.toFunctor,whiskerRight_comp_tensorHom_assoc, T.right_unit]
  simp [leftOperator]
  rfl

instance invertible : IsIso (actions P).cell := by
  have i (X : C) : IsIso ((actions P).cell.app X) := by rw [cell_eq]; infer_instance
  exact NatIso.isIso_of_isIso_app _

def exchange : P.functor ⋙ T.toFunctor ≅ T.toFunctor ⋙ P.functor :=
  asIso (actions P).cell

end Pair
end CatLib.HopfDouble
