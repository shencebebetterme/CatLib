/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:07:57 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Change
public import CatLib.FusionCategory.FusionMultiplicity.Relabel
public import CatLib.FusionCategory.FusionMultiplicity.SlotPermutation

/-! # Label and slot inversions in the two Izumi–Xu systems

The dual permutation of labels, the character permutation on multiplicity
slots and a scalar gauge realize the change of radical by tensor functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory MonoidalCategory FusionMultiplicity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (s : Branch)

def invert : Rules.Relabel (rules s) (rules s) where
  equiv := ⟨dual,dual,involutive,involutive⟩
  unit := by cases s <;> decide +kernel
  slots _ _ _ := Equiv.refl _
  allows := by cases s <;> decide +kernel

theorem reverse_lt : ∀ i : Fin s.mult, reverse i < s.mult := by
  cases s <;> decide +kernel

def slot (a b c : Label) (i : Fin s.mult) : Fin s.mult :=
  if (rules s).allows a b c i then ⟨reverse i,reverse_lt s i⟩ else i

theorem slot_twice : ∀ (a b c : Label) (i : Fin s.mult),
    slot s a b c (slot s a b c i) = i := by
  cases s <;> decide +kernel

def permutation : (rules s).SlotPermutation where
  perm a b c := ⟨slot s a b c,slot s a b c,slot_twice s a b c,slot_twice s a b c⟩
  unit a b c h := by
    apply Equiv.ext
    intro i
    exact (show ∀ (a b c : Label), a = (rules s).unit ∨ b = (rules s).unit →
        ∀ i : Fin s.mult, slot s a b c i = i by cases s <;> decide +kernel) a b c h i
  inactive a b c i h := by
    change slot s a b c i = i
    rw [slot,ite_eq_right h]

theorem perm_val (a b x : Label) (i : Fin s.mult) (h : (rules s).allows a b x i) :
    ((permutation s).perm (dual a) (dual b) (dual x) i).val = reverse i := by
  change (slot s _ _ _ i).val = _
  have e : (rules s).allows (dual a) (dual b) (dual x) i :=
    ((invert s).allows _ _ _ _).trans h
  rw [slot,ite_eq_left e]

def sign (a b x : Label) : ℂˣ := if negative a b x then -1 else 1

theorem scale_eq (a b x : Label) (i : Fin s.mult) (h : (rules s).allows a b x i) :
    (rules s).slotScale sign a b x i = (sign a b x : ℂ) := by
  unfold Rules.slotScale
  split
  · rfl
  · next w =>
    have e : a = 0 ∨ b = 0 := by
      change ¬ (a ≠ 0 ∧ b ≠ 0 ∧ _) at w
      tauto
    rcases e with rfl|rfl <;> simp [sign,negative]

theorem scale_ne (a b x : Label) (i : Fin s.mult) :
    (rules s).slotScale sign a b x i ≠ 0 := by
  unfold Rules.slotScale
  split
  · exact (sign a b x).ne_zero
  · exact one_ne_zero

end CatLib.IzumiXu.Galois
