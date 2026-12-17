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

theorem character_count : Nat.card (G →* kˣ) * Nat.card (commutator G) = Nat.card G := by
  let : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  rw [Nat.card_congr (Abelianization.lift : (G →* kˣ) ≃ (Abelianization G →* kˣ)),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  exact (commutator G).card_eq_card_quotient_mul_card_subgroup.symm

end CatLib
