/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:43:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Powers
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The Artin action commutes with tensor power comparisons

Crossings anywhere in a word can be moved through the map concatenating
two tensor powers. This verifies naturality for arbitrary internal braids.
-/

@[expose] public section
noncomputable section
namespace CatLib.Braid
open CategoryTheory MonoidalCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (X : C) {m n : ℕ}

local notation "σ" => ArtinBraid.crossing X (𝟙_ C)

/-- A crossing in the first power has its depth increased by the length
of the second. -/
theorem concat_crossing_left (m n i : ℕ) :
    (σ m i).hom ▷ power X n ≫ (concat X m n).hom =
      (concat X m n).hom ≫ (σ (m+n) (n+i)).hom := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact rightUnitor_naturality _
  | succ n ih =>
    rw [Nat.succ_add, concat_succ]
    change _ ▷ (power X n ⊗ X) ≫ _ = _ ≫ (σ (m+n) (n+i)).hom ▷ X
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, ih, comp_whiskerRight,
      Category.assoc]

private theorem last_tensor (A B : C) :
    A ◁ (lastCrossing X B).hom ≫ (α_ A (B ⊗ X) X).inv ≫ (α_ A B X).inv ▷ X =
    (α_ A (B ⊗ X) X).inv ≫ (α_ A B X).inv ▷ X ≫ (lastCrossing X (A ⊗ B)).hom := by
  simp only [lastCrossing, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerLeft_comp, Category.assoc]
  monoidal

/-- A crossing in the second power keeps its depth. -/
theorem concat_crossing_right (m n i : ℕ) (hi : i+1 < n) :
    power X m ◁ (σ n i).hom ≫ (concat X m n).hom =
      (concat X m n).hom ≫ (σ (m+n) i).hom := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
      let A := power X m
      let B := power X k
      change A ◁ (lastCrossing X B).hom ≫
          (α_ A (B ⊗ X) X).inv ≫ ((α_ A B X).inv ≫ (concat X m k).hom ▷ X) ▷ X =
        ((α_ A (B ⊗ X) X).inv ≫ ((α_ A B X).inv ≫ (concat X m k).hom ▷ X) ▷ X) ≫
          (lastCrossing X (power X (m+k))).hom
      have e := lastCrossing_natural X (concat X m k).hom
      change _ ▷ X ▷ X ≫ _ = _ ≫ _ ▷ X ▷ X at e
      simp only [comp_whiskerRight, Category.assoc, e]
      simpa only [Category.assoc] using
        congrArg (· ≫ (concat X m k).hom ▷ X ▷ X) (last_tensor X A B)
    | succ i =>
      rw [concat_succ]
      change _ ◁ (σ n i).hom ▷ X ≫ _ = _ ≫ (σ (m+n) i).hom ▷ X
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ih i (by omega),
        comp_whiskerRight, Category.assoc]

/-- The arrow of a braid on a tensor power. -/
abbrev act (g : GroupOn n) := (ArtinBraid.action X (𝟙_ C) n g).asIso

theorem act_one (n : ℕ) : act X (1 : GroupOn n) = Iso.refl _ := by
  rw [act, map_one]; rfl

theorem act_mul (g h : GroupOn n) : act X (g*h) = act X h ≪≫ act X g := by
  rw [act, map_mul]; rfl

theorem act_inv (g : GroupOn n) : act X g⁻¹ = (act X g).symm := by
  rw [act, map_inv]; rfl

theorem act_generator (i : Fin (n-1)) :
    act X (generator n i) = σ n i.val := by
  rw [act, action_generator]

theorem act_adjacent (n i : ℕ) (h : i+1 < n) : act X (adjacent n i) = σ n i := by
  rw [adjacent, dite_eq_left h, act_generator]

theorem concat_action_left (a : GroupOn m) (n : ℕ) :
    (act X a).hom ▷ power X n ≫ (concat X m n).hom =
      (concat X m n).hom ≫ (act X (ArtinBraid.insert (m+n) n m a)).hom := by
  induction a using ArtinBraid.induction with
  | one => simp only [map_one, act_one, Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.comp_id]
  | gen i =>
    rw [insert_generator (by omega), act_generator, act_adjacent _ _ _ (by omega),
      concat_crossing_left]
  | mul a b ha hb =>
    simp only [map_mul, act_mul, Iso.trans_hom, comp_whiskerRight, Category.assoc, ha]
    rw [← Category.assoc, hb, Category.assoc]
  | inv a ih =>
    simp only [map_inv, act_inv, Iso.symm_hom]
    rw [Iso.eq_comp_inv, Category.assoc, ← ih, ← Category.assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

theorem concat_action_right (m : ℕ) (b : GroupOn n) :
    power X m ◁ (act X b).hom ≫ (concat X m n).hom =
      (concat X m n).hom ≫ (act X (ArtinBraid.insert (m+n) 0 n b)).hom := by
  induction b using ArtinBraid.induction with
  | one => simp only [map_one, act_one, Iso.refl_hom, whiskerLeft_id, Category.id_comp, Category.comp_id]
  | gen i =>
    rw [insert_generator (by omega), act_generator, act_adjacent _ _ _ (by omega), Nat.zero_add,
      concat_crossing_right X _ _ _ (by omega)]
  | mul a b ha hb =>
    simp only [map_mul, act_mul, Iso.trans_hom, whiskerLeft_comp, Category.assoc, ha]
    rw [← Category.assoc, hb, Category.assoc]
  | inv a ih =>
    simp only [map_inv, act_inv, Iso.symm_hom]
    rw [Iso.eq_comp_inv, Category.assoc, ← ih, ← Category.assoc, ← whiskerLeft_comp,
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

end CatLib.Braid
