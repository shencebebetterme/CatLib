/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:38:16 +08:00
-/
module

import CatLib.Classification.RankFive.QuarticTrace.Enumeration

/-! # Orientation checks for quartic Galois orbits -/

open CatLib.RankFive.QuarticTrace

variable {G : Type*} [Group G] (size : Nat.card G = 4) (α : G → ℝ)
  (inj : Function.Injective α)

include size inj

/-- A constant weight still fixes the tie convention on Klein translates. -/
example (klein : ∀ g : G, g ^ 2 = 1) :
    ∃ w : Fin 4 ≃ G, w 0 = 1 ∧ α (w 3) < α (w 2) := by
  obtain ⟨w, unit, h | h⟩ := enumeration size (fun _ => 0) α (fun _ => le_rfl) inj
  · exact ⟨w, unit, h.2.2.2 rfl⟩
  · have sq := h.2.1 2
    have impossible : w 2 = w 0 := sq.trans ((klein (w 1)).trans unit.symm)
    exact ((by decide : (2 : Fin 4) ≠ 0) (w.injective impossible)).elim

/-- An element of order greater than two forces the oriented cyclic numbering. -/
example (g : G) (ne : g ^ 2 ≠ 1) :
    ∃ w : Fin 4 ≃ G, (∀ i, w i = w 1 ^ i.val) ∧ α (w 3) < α (w 1) := by
  obtain ⟨w, _, h | h⟩ := enumeration size (fun _ => 0) α (fun _ => le_rfl) inj
  · exact (ne (h.2.1 g)).elim
  · exact ⟨w, h.2⟩

#print axioms CatLib.QuarticFourier.numbered_group
#print axioms CatLib.RankFive.QuarticTrace.enumeration
