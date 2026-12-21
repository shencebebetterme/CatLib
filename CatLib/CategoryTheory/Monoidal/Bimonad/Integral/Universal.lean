/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:39:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.DualModules

/-! # Pointwise universal factorizations assemble into a universal transformation -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

open Opposite
variable {C : Type*} [Category* C]


def Universal {T I : C ⥤ C} (P : ∀ {K : C ⥤ C}, (T ⟶ K) → Prop) (v : T ⟶ I) :=
  P v ∧ ∀ {K : C ⥤ C} (c : T ⟶ K), P c → ∃! f : I ⟶ K, v ≫ f = c

structure Solution {X : C} (P : ∀ {Y : C}, (X ⟶ Y) → Prop) where
  obj : C
  arrow : X ⟶ obj
  prop : P arrow
  desc {Y : C} (f : X ⟶ Y) (h : P f) : ∃! g : obj ⟶ Y, arrow ≫ g = f

namespace Solution

variable {T : C ⥤ C} {P : ∀ X : C, ∀ {Y : C}, (T.obj X ⟶ Y) → Prop}
    (s : ∀ X, Solution (P X))
    (pre : ∀ {X Y Z : C} (f : X ⟶ Y) (u : T.obj Y ⟶ Z), P Y u → P X (T.map f ≫ u))

theorem cancel {X : C} {Q : ∀ {Y : C}, (X ⟶ Y) → Prop} (q : Solution Q)
    {Y : C} (a b : q.obj ⟶ Y) (h : q.arrow ≫ a = q.arrow ≫ b)
    (e : Q (q.arrow ≫ b)) : a = b :=
  (q.desc _ e).unique h rfl

def functor : C ⥤ C where
  obj X := (s X).obj
  map {X Y} f := ((s X).desc _ (pre f _ (s Y).prop)).choose
  map_id X := ((s X).desc _ (pre (𝟙 X) _ (s X).prop)).unique
    ((s X).desc _ (pre (𝟙 X) _ (s X).prop)).choose_spec.1 (by simp)
  map_comp {X Y Z} f g := ((s X).desc _ (pre (f ≫ g) _ (s Z).prop)).unique
    ((s X).desc _ (pre (f ≫ g) _ (s Z).prop)).choose_spec.1 (by
      rw [← assoc,((s X).desc _ (pre f _ (s Y).prop)).choose_spec.1,
        assoc,((s Y).desc _ (pre g _ (s Z).prop)).choose_spec.1,T.map_comp,assoc])

def solution : T ⟶ functor s pre where
  app X := (s X).arrow
  naturality X Y f := ((s X).desc _ (pre f _ (s Y).prop)).choose_spec.1.symm

theorem universal : Universal (fun {_} c => ∀ X, P X (c.app X)) (solution s pre) := by
  refine ⟨fun X => (s X).prop,?_⟩
  intro K c h
  choose d w using fun X => ((s X).desc _ (h X)).exists
  have a {X Y} (f : X ⟶ Y) : (functor s pre).map f ≫ d Y = d X ≫ K.map f := by
    apply ((s X).desc _ (pre f _ (h Y))).unique
    · rw [← assoc]
      erw [((s X).desc _ (pre f _ (s Y).prop)).choose_spec.1,assoc,w]
    · rw [← assoc,w,c.naturality]
  exact ⟨⟨d,fun _ _ f => a f⟩,NatTrans.ext (funext w),fun g hg =>
    NatTrans.ext (funext fun X => ((s X).desc _ (h X)).unique (NatTrans.congr_app hg X) (w X))⟩

end Solution
end CatLib.Bimonad.Integral
