/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:31:03 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Prepend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Concatenation of multilinear cochains

First apply `g` on its block, keeping the second block fixed. Then
apply `f` to the outgoing coefficient of `g` and the second block.
The output parameter `R` stores the first block, so no strictness
or implicit change of parenthesization is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable {n m : ℕ} {P R W P' R' Q V : D}

/-- The unsigned composition in FGS Theorem 4.12. -/
def concat (f : Family F n Q (𝟙_ D) V) :
    {m : ℕ} → {P R : D} → Family F m P R Q → Family F (n+m) P R V
  | 0, _, R, g => prepend R (g PUnit.unit) (ρ_ R).hom f
  | _+1, _, _, g => fun w => concat f (atHead g w.1) w.2

theorem concat_zero (f : Family F n Q (𝟙_ D) V) (g : Family F 0 P R Q) :
    concat f g = prepend R (g PUnit.unit) (ρ_ R).hom f := rfl

theorem concat_head (f : Family F n Q (𝟙_ D) V) (g : Family F (m+1) P R Q) (X : C) :
    atHead (n := n+m) (concat f g) X = concat f (atHead g X) := rfl

/-- Adding an initial parameter commutes with applying the cochain
on the second block. -/
theorem prepend_concat (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R')
    (f : Family F n Q (𝟙_ D) V) (g : Family F m P R Q) :
    prepend W a b (concat f g) = concat f (prepend W a b g) := by
  induction m generalizing P R P' R' with
  | zero =>
    rw [concat_zero, concat_zero, prepend_prepend]
    change prepend (W ⊗ R) _ _ f = prepend R'
      (a ≫ W ◁ g PUnit.unit ≫ (α_ W R Q).inv ≫ b ▷ Q) _ f
    rw [← assoc (W ◁ _), ← assoc a _ (b ▷ Q), prepend_slide]
    congr 1
    monoidal
  | succ m ih =>
    funext w
    exact congrFun (ih (a ▷ _ ≫ (α_ W P _).hom) ((α_ W R _).inv ≫ b ▷ _)
      (atHead g w.1)) w.2

theorem prepend_unit (a : P' ⟶ P) (b : R ⟶ R') (t : Family F n P R Q) :
    prepend (𝟙_ D) (a ≫ (λ_ P).inv) ((λ_ R).hom ≫ b) t = change a b t := by
  induction n generalizing P P' R R' with
  | zero =>
    funext w
    change (a ≫ (λ_ P).inv) ≫ (𝟙_ D) ◁ t w ≫ (α_ _ _ _).inv ≫
      ((λ_ R).hom ≫ b) ▷ Q = a ≫ t w ≫ b ▷ Q
    monoidal
  | succ n ih =>
    funext w
    let X := F.obj w.1
    refine Eq.trans ?_ (congrFun (ih (a ▷ X) (b ▷ X) (atHead t w.1)) w.2)
    change prepend (𝟙_ D) ((a ≫ (λ_ P).inv) ▷ X ≫ (α_ _ _ _).hom)
      ((α_ _ _ _).inv ≫ ((λ_ R).hom ≫ b) ▷ X) (atHead t w.1) w.2 = _
    refine congrFun (congrArg₂ (fun u v => prepend (𝟙_ D) u v (atHead t w.1)) ?_ ?_) w.2 <;>
      monoidal

theorem concat_unit (a : P ⟶ Q) (f : Family F n Q (𝟙_ D) V) :
    concat f (m := 0) (fun _ => a ≫ (λ_ Q).inv : Family F 0 P (𝟙_ D) Q) =
      change a (𝟙 _) f := by
  rw [concat_zero, ← prepend_unit]
  congr 1
  monoidal

end CatLib.DavydovYetter.Bar
