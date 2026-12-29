/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:45:46 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Step

/-! # Iterating the one-crossing normal form -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory
variable {p : Parameters} {σ : Shape}

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : Skein p X σ} {t : Skein p X' σ}
open Skein
local notation "U" => Y ⊗ X
local notation "V" => Y' ⊗ X'
local notation "G" => g X Y
local notation "G'" => g X' Y'
local notation "E" => s.e Y
local notation "E'" => t.e Y'

namespace Step
variable {R : Reln (Y ⊗ X) (Y' ⊗ X')}
    {a b : (Y ⊗ X) ⟶ (Y ⊗ X)} {a' b' : (Y' ⊗ X') ⟶ (Y' ⊗ X')}
    {f h : ((Y ⊗ X)) ⊗ X ⟶ ((Y ⊗ X)) ⊗ X} {f' h' : ((Y' ⊗ X')) ⊗ X' ⟶ ((Y' ⊗ X')) ⊗ X'}

local notation "M" => Step s t R
local notation "N" => Step s t (M)
local notation "J" => Iso.inv (lastCrossing X Y)
local notation "J'" => Iso.inv (lastCrossing X' Y')

theorem Test.cross (P : Joint R) : Test s t M G G' := by
  have c : M G G' := Step.cross P
  have d : M E E' := Step.proj P
  constructor
  · rw [braid,braid]
    exact Step.over c c
  rw [s.left_slide,t.left_slide]
  exact Step.over d c

theorem Test.proj (P : Joint R) (Q : Joint M) : Test s t M E E' := by
  have c : M G G' := Step.cross P
  have d : M E E' := Step.proj P
  have v : M J J' := Step.inv P
  have u : N (J ▷ X ≫ s.e (U)) (J' ▷ X' ≫ t.e (V)) := (Step.proj Q).pre Q v
  constructor
  · rw [s.slide_g,t.slide_g]
    exact (((Step.cut v c).smul _).add (((Step.cross Q).post Q d).smul _)).add (u.smul _)
  rw [s.slide_e,t.slide_e]
  exact u.smul _

theorem Test.all (P : Joint R) (Q : Joint M) (v : M f f') : Test s t M f f' := by
  induction v with
  | up u =>
    simpa only [comp_id] using (Test.one (s:=s) (t:=t) Q).pre Q (Step.up u)
  | over a b =>
    exact ((Test.cross (s:=s) (t:=t) P).post Q (Step.up b)).pre Q (Step.up a)
  | cut a b =>
    exact ((Test.proj P Q).post Q (Step.up b)).pre Q (Step.up a)
  | add _ _ i j => exact i.add j
  | smul c _ i => exact i.smul c

theorem again (P : Joint R) (Q : Joint M) : Joint (Step s t (Step s t R)) :=
  joint Q fun _ _ v => Test.all P Q v

end Step
end CatLib.BraidTower
