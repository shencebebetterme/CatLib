/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:54:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TransportSquare
public import CatLib.FusionCategory.Fermionic.Zesting.Raw

/-! # Transporting a homogeneous morphism through a braided tensor functor -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open TransportSquare (Commutes)
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
open Functor.Monoidal Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]
variable {J : C ⥤ D} [J.Braided] {f : C} {g : D}

variable (t : g ≅ J.obj f) {X Y X' Y' : C} {U V U' V' : D}
  (x : U ≅ J.obj X) (y : V ≅ J.obj Y)

def liftTensor (a b : Bool) : tensor g a b U V ≅ J.obj (tensor f a b X Y) :=
  match a,b with
  | true,true => TransportSquare.pair t (TransportSquare.pair x y)
  | false,_ => TransportSquare.pair x y
  | true,false => TransportSquare.pair x y

theorem lift_pair {x' : U' ≅ J.obj X'} {y' : V' ≅ J.obj Y'}
    {l : X ⟶ X'} {m : Y ⟶ Y'} {u : U ⟶ U'} {v : V ⟶ V'}
    (h : Commutes x x' l u) (k : Commutes y y' m v) (a b : Bool) :
    Commutes (liftTensor t x y a b) (liftTensor t x' y' a b)
      (pair f a b l m) (pair g a b u v) := by
  cases a <;> cases b
  · exact h.tensor k
  · exact h.tensor k
  · exact h.tensor k
  exact (h.tensor k).left t

end CatLib.Fermionic.Zest
