/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:14:55 +08:00
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.GroupTheory.Index

/-! # Counting one-dimensional characters of a finite group -/

@[expose] public section
namespace CatLib
variable (k G : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]

/-- One-dimensional characters are counted by the abelianization. -/
theorem card_characters_eq_abelianization :
    Nat.card (G →* kˣ) = Nat.card (Abelianization G) := by
  let : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  rw [Nat.card_congr (Abelianization.lift : (G →* kˣ) ≃ (Abelianization G →* kˣ)),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]

theorem character_count : Nat.card (G →* kˣ) * Nat.card (commutator G) = Nat.card G := by
  rw [card_characters_eq_abelianization]
  exact (commutator G).card_eq_card_quotient_mul_card_subgroup.symm

theorem subsingleton_characters_iff :
    Subsingleton (G →* kˣ) ↔ commutator G = ⊤ := by
  have h := character_count k G
  constructor
  · intro i
    have one := Nat.card_eq_one_iff_unique.mpr
      (show Subsingleton (G →* kˣ) ∧ Nonempty (G →* kˣ) from ⟨i,⟨1⟩⟩)
    rw [one,one_mul] at h
    exact (commutator G).eq_top_of_card_eq h
  · intro e
    rw [e, Subgroup.card_top] at h
    exact (Nat.card_eq_one_iff_unique.mp (Nat.eq_of_mul_eq_mul_right Nat.card_pos
      (h.trans (one_mul _).symm))).1

end CatLib
