/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:03:52 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Strands
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Crossing an entire block and moving one block past two -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory
variable {p : Parameters} {σ : Shape}

variable {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : LocalRule p X σ} {t : LocalRule p X' σ}
open LocalRule
open TensorLink
variable {n : ℕ}
variable {A B H I : C} {A' B' H' I' : D}
variable {Z' : D}
open BraidedCategory
namespace Strands

def empty (X : C) (X' : D) : Place X X' (𝟙_ C) (𝟙_ D) :=
  ⟨0,Iso.refl _,Iso.refl _⟩

variable (a : Strands s t A A') (b : Strands s t B B')
local notation "P" => empty X X'

def point := (a.act P).change (λ_ A) (λ_ A')

theorem out : Matched s t (a.act P) a.point (λ_ A).hom (λ_ A').hom := Place.forward _ _ _
theorem into : Matched s t a.point (a.act P) (λ_ A).inv (λ_ A').inv := Place.backward _ _ _

private theorem join_out (A B : C) :
    (α_ (𝟙_ C) A B).hom ≫ (λ_ (A ⊗ B)).hom = (λ_ A).hom ▷ B := by monoidal

private theorem join_in (A B : C) :
    (λ_ (A ⊗ B)).inv ≫ (α_ (𝟙_ C) A B).inv = (λ_ A).inv ▷ B := by monoidal

theorem ungroup (a : Strands s t A A') (b : Strands s t B B') :
    Matched s t (a.join b).point (b.act a.point) (𝟙 _) (𝟙 _) := by
  have h := (((a.join b).into).comp (a.assoc_inv b P)).comp (b.right a.out)
  simpa only [join_in,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight] using h

theorem group (a : Strands s t A A') (b : Strands s t B B') :
    Matched s t (b.act a.point) (a.join b).point (𝟙 _) (𝟙 _) := by
  have h := (b.right a.into).comp ((a.assoc_hom b P).comp (a.join b).out)
  simpa only [join_out,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight] using h

variable [BraidedCategory C] [BraidedCategory D]

private theorem swap_empty (A B : C) :
    (λ_ A).inv ▷ B ≫ swap (𝟙_ C) A B ≫ (λ_ B).hom ▷ A = (β_ A B).hom := by
  unfold swap
  calc
    _ = (λ_ (A ⊗ B)).inv ≫ (𝟙_ C) ◁ (β_ A B).hom ≫ (λ_ (B ⊗ A)).hom := by monoidal
    _ = _ := by rw [leftUnitor_naturality,Iso.inv_hom_id_assoc]

variable {a b}

theorem Cross.point (u : a.Cross b) : Matched s t (b.act a.point) (a.act b.point)
    (β_ A B).hom (β_ A' B').hom := by
  rw [← swap_empty,← swap_empty]
  exact (b.right a.into).comp ((u P).comp (a.right b.out))

theorem Cross.shift (u : a.Cross a) :
    Matched s t (a.act (a.act a.point)) (a.act (a.act a.point))
      (rotate A).hom (rotate A').hom := by
  have h := (a.right (a.group a)).comp
    ((Cross.point (Cross.left u u)).comp (a.assoc_inv a a.point))
  simpa only [id_whiskerRight,id_comp,rotate,Iso.trans_hom,Iso.symm_hom] using h

end Strands
end CatLib.BraidTower
