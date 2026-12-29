/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:24:43 +08:00
-/
module

public import Mathlib.GroupTheory.GroupAction.CardCommute

/-! # Counting conjugacy classes in finite coordinates -/

@[expose] public section
namespace CatLib.RankFive

/-- Count commuting pairs in a concrete system of coordinates to compute
the class number. The multiplication in the ambient group may be opaque. -/
theorem classNumber_of_coordinates {A G : Type*} [Fintype A] [Group G]
    (e : A ≃ G) (p : A × A → Prop) [DecidablePred p]
    (comm : ∀ a b, p (a,b) ↔ Commute (e a) (e b)) {n : ℕ}
    (count : (Finset.univ.filter p).card = n * Fintype.card A) :
    Nat.card (ConjClasses G) = n := by
  let f : {z // p z} ≃ {z : G × G // Commute z.1 z.2} :=
    (Equiv.prodCongr e e).subtypeEquiv (fun z => comm z.1 z.2)
  have h := Nat.card_congr f
  rw [card_comm_eq_card_conjClasses_mul_card,← Nat.card_congr e,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := A),Fintype.card_subtype,count] at h
  have : Nonempty A := ⟨e.symm 1⟩
  exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := A)) h.symm

end CatLib.RankFive
