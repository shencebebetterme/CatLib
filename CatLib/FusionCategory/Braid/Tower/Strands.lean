/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:03:08 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Placement
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Adjacent blocks of strands in matched braid towers -/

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

structure Strands (s : Skein p X σ) (t : Skein p X' σ) (A : C) (A' : D) where
  act : ∀ {Y Y'}, Place X X' Y Y' → Place X X' (Y ⊗ A) (Y' ⊗ A')
  right : ∀ {Y Y' Z Z'} {P : Place X X' Y Y'} {Q : Place X X' Z Z'} {f g},
    Matched s t P Q f g → Matched s t (act P) (act Q) (f ▷ A) (g ▷ A')

namespace Strands

def single (s : Skein p X σ) (t : Skein p X' σ) : Strands s t X X' where
  act P := ⟨P.length+1,whiskerRightIso P.left X,whiskerRightIso P.right X'⟩
  right u := u.next

def join (a : Strands s t A A') (b : Strands s t B B') : Strands s t (A ⊗ B) (A' ⊗ B') where
  act P := (b.act (a.act P)).change (α_ _ _ _) (α_ _ _ _)
  right := by
    intro Y Y' Z Z' P Q f g u
    have h := ((b.act (a.act P)).backward (α_ Y A B) (α_ Y' A' B')).comp
      ((b.right (a.right u)).comp ((b.act (a.act Q)).forward (α_ Z A B) (α_ Z' A' B')))
    simpa only [associator_naturality_left,Iso.inv_hom_id_assoc] using h

variable (a : Strands s t A A') (b : Strands s t B B') (c : Strands s t H H')
    (P : Place X X' Z Z')

theorem assoc_hom :
    Matched s t (b.act (a.act P)) ((a.join b).act P) (α_ _ _ _).hom (α_ _ _ _).hom :=
  Place.forward _ _ _

theorem assoc_inv :
    Matched s t ((a.join b).act P) (b.act (a.act P)) (α_ _ _ _).inv (α_ _ _ _).inv :=
  Place.backward _ _ _

def swap (Z A B : C) := (α_ Z A B).hom ≫ Z ◁ (β_ A B).hom ≫ (α_ Z B A).inv

def Cross (a : Strands s t A A') (b : Strands s t B B') : Prop :=
  ∀ {Z Z'} (P : Place X X' Z Z'), Matched s t (b.act (a.act P)) (a.act (b.act P))
    (swap Z A B) (swap Z' A' B')

theorem single_cross (s : Skein p X σ) (t : Skein p X' σ) :
    (single s t).Cross (single s t) := by
  intro Z Z' P
  apply Matched.self_iff.mpr
  have nat : (P.left.hom ▷ X) ▷ X ≫ swap Z X X = g X (tower X P.length) ≫
      (P.left.hom ▷ X) ▷ X := lastCrossing_natural X P.left.hom
  have nat' : (P.right.hom ▷ X') ▷ X' ≫ swap Z' X' X' = g X' (tower X' P.length) ≫
      (P.right.hom ▷ X') ▷ X' := lastCrossing_natural X' P.right.hom
  simp only [single,whiskerRightIso_hom,whiskerRightIso_inv,reassoc_of% nat,
    reassoc_of% nat',← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,comp_id]
  exact Both.cross s t _

private theorem swap_left (Z A B H : C) :
    (α_ Z A B).inv ▷ H ≫ swap (Z ⊗ A) B H ≫ swap Z A H ▷ B ≫ (α_ (Z ⊗ H) A B).hom =
      swap Z (A ⊗ B) H := by
  simp only [swap,braiding_tensor_left_hom,comp_whiskerRight,whiskerLeft_comp]
  monoidal

private theorem swap_right (Z A B H : C) :
    (α_ (Z ⊗ A) B H).inv ≫ swap Z A B ▷ H ≫ swap (Z ⊗ B) A H ≫ (α_ Z B H).hom ▷ A =
      swap Z A (B ⊗ H) := by
  simp only [swap,braiding_tensor_right_hom,comp_whiskerRight,whiskerLeft_comp]
  monoidal

variable {a b c}

theorem Cross.left (u : a.Cross c) (v : b.Cross c) : (a.join b).Cross c := by
  intro Z Z' P
  rw [← swap_left,← swap_left]
  exact (c.right (a.assoc_inv b P)).comp ((v (a.act P)).comp
    ((b.right (u P)).comp (a.assoc_hom b (c.act P))))

theorem Cross.right (u : a.Cross b) (v : a.Cross c) : a.Cross (b.join c) := by
  intro Z Z' P
  rw [← swap_right,← swap_right]
  exact (b.assoc_inv c (a.act P)).comp ((c.right (u P)).comp
    ((v (b.act P)).comp (a.right (b.assoc_hom c P))))

theorem Cross.double (u : a.Cross a) : (a.join a).Cross (a.join a) :=
  Cross.left (u.right u) (u.right u)

end Strands
end CatLib.BraidTower
