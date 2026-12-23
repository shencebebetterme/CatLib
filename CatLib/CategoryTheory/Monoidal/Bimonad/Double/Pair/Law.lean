/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:43:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Exchange
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.LiftTensor
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OpmonoidalLaw

/-! # The distributive law and multiplication of the double of a pair -/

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
variable [Q.OplaxMonoidal] (P : Centralizer (cross Q)) (M : T.Algebra)
local notation "Z₀" => Universal.obj (P M.A)
local notation "p₀" => lifted P

omit [Q.OplaxMonoidal] in
@[reassoc]
theorem recover :
    (actions P).cell.app M.A ≫ P.map M.a = ((lifted P) M).obj.a :=
  (actions P).recover M

def law : Distributive T P.oplaxMonad :=
  Lifting.distributive (S := P.oplaxMonad) (actions P).lifting (by
    intro N
    have h := ((lifted P).unit N).h
    rw [lifted_unit] at h
    erw [recover P N]
    exact h) (by
    intro N
    have h := ((lifted P).mul N).h
    rw [lifted_mul] at h
    erw [recover P N,recover P ((lifted P) N).obj]
    exact h)

instance law_iso : IsIso (law P).cell := invertible P

abbrev double := Cross.product T (lifted P).oplaxMonad

theorem double_unit (X : C) :
    (double P).η.app X = T.η.app X ≫ P.unit (T.obj X) := by
  unfold double
  rw [product_unit]
  exact congrArg (T.η.app X ≫ ·) (lifted_unit P (T.free.obj X))

theorem double_mul (X : C) :
    (double P).μ.app X = P.map ((law P).cell.app (T.obj X) ≫ P.map (T.μ.app X)) ≫
      P.mul (T.obj X) := by
  unfold double
  rw [product_mul]
  change ((lifted P).map (action ((lifted P) (T.free.obj X)).obj)).f ≫
    ((lifted P).mul (T.free.obj X)).f = _
  erw [lifted_map,lifted_mul,recover P (T.free.obj X)]
  rfl

end Pair
end CatLib.HopfDouble
