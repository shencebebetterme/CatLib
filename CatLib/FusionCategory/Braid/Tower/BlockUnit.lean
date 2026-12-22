/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:04:42 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.BlockBraids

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
variable {p : Parameters}

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : Skein p X} {t : Skein p X'}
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

def pair (s : Skein p X) (t : Skein p X') := (single s t).join (single s t)
def four (s : Skein p X) (t : Skein p X') := (pair s t).join (pair s t)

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
  simpa only [pair,Skein.e,last,assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,comp_id] using h

theorem unit_at_point (s : Skein p X) (t : Skein p X') :
    Matched s t (pair s t).point (pair s t).point (projector s.unit) (projector t.unit) := by
  have h := (pair s t).into.comp ((unit_on_pair s t (empty X X')).comp (pair s t).out)
  simpa only [leftUnitor_naturality,Iso.inv_hom_id_assoc] using h

theorem unit_four (s : Skein p X) (t : Skein p X') :
    Matched s t (four s t).point (four s t).point
      ((unitPair s.unit).r ≫ (unitPair s.unit).i)
      ((unitPair t.unit).r ≫ (unitPair t.unit).i) := by
  let u := pair s t
  have h := (u.ungroup u).comp (((u.right (unit_at_point s t)).comp
    (unit_on_pair s t u.point)).comp (u.group u))
  simpa only [four,u,id_comp,comp_id,unitPair_proj,projector,MonoidalCategory.tensorHom_def] using h

end Strands
end CatLib.BraidTower
