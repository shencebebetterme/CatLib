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
open TransportSquare (Commutes)
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
open Functor.Monoidal Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]
variable {J : C ⥤ D} [J.Braided] {f : C} {g : D}

variable (t : g ≅ J.obj f) {X Y Z : C} {U V W : D}
  (x : U ≅ J.obj X) (y : V ≅ J.obj Y) (z : W ≅ J.obj Z)

theorem lift_slide :
    Commutes (TransportSquare.pair t (TransportSquare.pair x (TransportSquare.pair y z)))
      (TransportSquare.pair x (TransportSquare.pair t (TransportSquare.pair y z)))
      (slide f X Y Z).hom (slide g U V W).hom :=
  (TransportSquare.associate t x (TransportSquare.pair y z)).inverse.comp
    (((Commutes.braid t x).right (TransportSquare.pair y z)).comp
      (TransportSquare.associate x t (TransportSquare.pair y z)))

variable [Preadditive C] [Linear ℂ C]
    [Preadditive D] [Linear ℂ D] [J.Linear ℂ]

theorem lift_crossing (v : ℂˣ) (a b : Bool) :
    Commutes (liftTensor t x y a b) (liftTensor t y x b a)
      (crossing f v a b X Y).hom (crossing g v a b U V).hom := by
  cases a <;> cases b
  · exact Commutes.braid x y
  · exact Commutes.braid x y
  · exact Commutes.braid x y
  exact ((Commutes.braid x y).left t).smul (v : ℂ)

theorem lift_assoc (w : ℂˣ) (a b c : Bool) :
    Commutes (liftTensor t (liftTensor t x y a b) z (a ^^ b) c)
      (liftTensor t x (liftTensor t y z b c) a (b ^^ c))
      (assoc f w a b c X Y Z).hom (assoc g w a b c U V W).hom := by
  have d := TransportSquare.associate x y z
  have e := (TransportSquare.associate t (TransportSquare.pair x y) z).comp (d.left t)
  cases a <;> cases b <;> cases c
  · exact d
  · exact d
  · exact d
  · exact (d.left t).comp (lift_slide t x y z)
  · exact d
  · exact d.left t
  · exact e
  exact (e.comp (lift_slide t x y z)).smul (w : ℂ)

end CatLib.Fermionic.Zest
