/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:04:42 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.BlockOperators

/-! # The distinguished unit summand in a block of four strands -/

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
open TensorLink
variable {n : ℕ}
variable {A B H I : C} {A' B' H' I' : D}
variable {Z' : D}
open BraidedCategory
namespace Strands

def unitPair (d : Retract (𝟙_ C) A) : Retract (𝟙_ C) (A ⊗ A) where
  i := (λ_ (𝟙_ C)).inv ≫ (d.i ⊗ₘ d.i)
  r := (d.r ⊗ₘ d.r) ≫ (λ_ (𝟙_ C)).hom
  retract := by
    rw [assoc,tensorHom_comp_tensorHom_assoc,d.retract,tensorHom_id,id_whiskerRight,id_comp,
      Iso.inv_hom_id]

theorem unitPair_proj (d : Retract (𝟙_ C) A) :
    (unitPair d).r ≫ (unitPair d).i = (d.r ≫ d.i) ⊗ₘ (d.r ≫ d.i) := by
  simp only [unitPair,assoc,Iso.hom_inv_id_assoc,tensorHom_comp_tensorHom]

def Anchored (a : Strands s t A A') (u : Retract (𝟙_ C) A) (v : Retract (𝟙_ D) A') : Prop :=
  a.Matches (u.r ≫ u.i) (v.r ≫ v.i)

theorem Anchored.projection {a : Strands s t A A'} {u : Retract (𝟙_ C) A}
    {v : Retract (𝟙_ D) A'} (h : a.Anchored u v) :
    Matched s t a.point a.point (u.r ≫ u.i) (v.r ≫ v.i) :=
  Matches.point h

theorem Anchored.double {a : Strands s t A A'} {u : Retract (𝟙_ C) A}
    {v : Retract (𝟙_ D) A'} (h : a.Anchored u v) :
    (a.join a).Anchored (unitPair u) (unitPair v) := by
  rw [Anchored,unitPair_proj,unitPair_proj]
  exact Matches.tensor h h

def pair (s : Skein p X σ) (t : Skein p X' σ) := (single s t).join (single s t)
def four (s : Skein p X σ) (t : Skein p X' σ) := (pair s t).join (pair s t)

theorem pair_unit (s : Skein p X) (t : Skein p X') (P : Place X X' Z Z') :
    Matched s t ((single s t).act ((single s t).act P))
      ((single s t).act ((single s t).act P)) (s.e Z) (t.e Z') := by
  apply Matched.self_iff.mpr
  have a : (P.left.hom ▷ X) ▷ X ≫ s.e Z =
      s.e (tower X P.length) ≫ (P.left.hom ▷ X) ▷ X :=
    last_natural _ (projector s.unit)
  have b : (P.right.hom ▷ X') ▷ X' ≫ t.e Z' =
      t.e (tower X' P.length) ≫ (P.right.hom ▷ X') ▷ X' :=
    last_natural _ (projector t.unit)
  simp only [single,whiskerRightIso_hom,whiskerRightIso_inv,reassoc_of% a,reassoc_of% b,
    ← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,comp_id]
  exact Both.proj s t _

theorem unit_on_pair (s : Skein p X) (t : Skein p X') (P : Place X X' Z Z') :
    Matched s t ((pair s t).act P) ((pair s t).act P)
      (Z ◁ projector s.unit) (Z' ◁ projector t.unit) := by
  have h := ((single s t).assoc_inv (single s t) P).comp
    ((pair_unit s t P).comp ((single s t).assoc_hom (single s t) P))
  simpa only [pair,Skein.e,Shape.cut,last,assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,comp_id] using h

theorem unit_at_point (s : Skein p X) (t : Skein p X') :
    Matched s t (pair s t).point (pair s t).point (projector s.unit) (projector t.unit) :=
  Anchored.projection (u:=s.unit) (v:=t.unit) (unit_on_pair s t)

theorem unit_four (s : Skein p X) (t : Skein p X') :
    Matched s t (four s t).point (four s t).point
      ((unitPair s.unit).r ≫ (unitPair s.unit).i)
      ((unitPair t.unit).r ≫ (unitPair t.unit).i) :=
  Anchored.projection (a:=four s t) (u:=unitPair s.unit) (v:=unitPair t.unit)
    (Anchored.double (a:=pair s t) (u:=s.unit) (v:=t.unit) (unit_on_pair s t))

end Strands
end CatLib.BraidTower
