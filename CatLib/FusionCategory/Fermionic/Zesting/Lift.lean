/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Transport

/-! # The zested tensorator and its coherence -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
open Functor.Monoidal Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]
variable {J : C ⥤ D} [J.Braided] [J.Linear ℂ] {f : C} {g : D}

variable (t : g ≅ J.obj f) {X Y Z X' Y' : C} {U V W U' V' : D}
  (x : U ≅ J.obj X) (y : V ≅ J.obj Y) (z : W ≅ J.obj Z)

def liftTensor (a b : Bool) : tensor g a b U V ≅ J.obj (tensor f a b X Y) :=
  match a,b with
  | true,true => combine t (combine x y)
  | false,_ => combine x y
  | true,false => combine x y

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

theorem lift_crossing (v : ℂˣ) (a b : Bool) :
    Commutes (liftTensor t x y a b) (liftTensor t y x b a)
      (crossing f v a b X Y).hom (crossing g v a b U V).hom := by
  cases a <;> cases b
  · exact Commutes.braid x y
  · exact Commutes.braid x y
  · exact Commutes.braid x y
  exact ((Commutes.braid x y).left t).smul v

theorem lift_slide :
    Commutes (combine t (combine x (combine y z))) (combine x (combine t (combine y z)))
      (slide f X Y Z).hom (slide g U V W).hom :=
  (Commutes.assoc t x (combine y z)).symm.comp
    (((Commutes.braid t x).right (combine y z)).comp (Commutes.assoc x t (combine y z)))

theorem lift_assoc (w : ℂˣ) (a b c : Bool) :
    Commutes (liftTensor t (liftTensor t x y a b) z (a ^^ b) c)
      (liftTensor t x (liftTensor t y z b c) a (b ^^ c))
      (assoc f w a b c X Y Z).hom (assoc g w a b c U V W).hom := by
  have d := Commutes.assoc x y z
  have e := (Commutes.assoc t (combine x y) z).comp (d.left t)
  cases a <;> cases b <;> cases c
  · exact d
  · exact d
  · exact d
  · exact (d.left t).comp (lift_slide t x y z)
  · exact d
  · exact d.left t
  · exact e
  exact (e.comp (lift_slide t x y z)).smul w

end CatLib.Fermionic.Zest