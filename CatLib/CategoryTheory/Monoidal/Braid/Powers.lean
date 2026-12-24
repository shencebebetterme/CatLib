/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:42:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Braided
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Coherent concatenation of left-associated tensor powers

The power of an object is built by adjoining copies on the right, as in
`ArtinBraid.action`. The comparison maps need no braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.Braid
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] [MonoidalCategory C] (X : C)

/-- The tensor power with a unit at the left. -/
abbrev power : ℕ → C := InvolutiveCrossing.power (tensorRight X) (𝟙_ C)

theorem power_succ (m : ℕ) : power X (m+1) = power X m ⊗ X := rfl

/-- The canonical rebracketing of a pair of powers. -/
def concat (m : ℕ) : (n : ℕ) → power X m ⊗ power X n ≅ power X (m+n)
  | 0 => ρ_ _
  | n+1 => (α_ (power X m) (power X n) X).symm ≪≫ whiskerRightIso (concat m n) X

theorem concat_succ (m n : ℕ) :
    (concat X m (n+1)).hom = (α_ (power X m) (power X n) X).inv ≫ (concat X m n).hom ▷ X := rfl

private theorem transport_succ {m n : ℕ} (h : m = n) :
    eqToHom (congrArg (power X) (congrArg Nat.succ h)) =
      eqToHom (congrArg (power X) h) ▷ X := by
  cases h
  simp

theorem concat_unit (n : ℕ) :
    (concat X 0 n).hom ≫ eqToHom (congrArg (power X) (Nat.zero_add n)) =
      (λ_ (power X n)).hom := by
  induction n with
  | zero =>
    change (ρ_ (𝟙_ C)).hom ≫ 𝟙 _ = (λ_ (𝟙_ C)).hom
    rw [Category.comp_id, unitors_equal]
  | succ n ih =>
    rw [concat_succ, Category.assoc]
    erw [transport_succ X (Nat.zero_add n), ← comp_whiskerRight, ih]
    change _ = (λ_ (power X n ⊗ X)).hom
    change (α_ (𝟙_ C) _ _).inv ≫ _ = _
    monoidal

theorem concat_assoc (l m n : ℕ) :
    (concat X l m).hom ▷ power X n ≫ (concat X (l+m) n).hom ≫
      eqToHom (congrArg (power X) (Nat.add_assoc l m n)) =
    (α_ (power X l) (power X m) (power X n)).hom ≫
      power X l ◁ (concat X m n).hom ≫ (concat X l (m+n)).hom := by
  induction n with
  | zero =>
    change (concat X l m).hom ▷ (𝟙_ C) ≫ (ρ_ _).hom ≫ 𝟙 _ =
      (α_ _ _ (𝟙_ C)).hom ≫ _ ◁ (ρ_ _).hom ≫ (concat X l m).hom
    rw [Category.comp_id, rightUnitor_naturality, ← Category.assoc]
    monoidal
  | succ n ih =>
    erw [concat_succ, concat_succ, concat_succ X l (m+n)]
    erw [transport_succ X (Nat.add_assoc l m n)]
    erw [Category.assoc _ (_ ▷ X), ← comp_whiskerRight, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight, ih]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    change _ = (α_ (power X l) (power X m) (power X n ⊗ X)).hom ≫ _
    rw [associator_inv_naturality_middle_assoc]
    monoidal

end CatLib.Braid
