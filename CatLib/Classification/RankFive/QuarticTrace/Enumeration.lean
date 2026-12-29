/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:37:33 +08:00
-/
module

public import CatLib.NumberTheory.QuarticFourier

/-!
# Ordered quartic Galois orbits

The Klein group permits arbitrary permutations of the nontrivial translates.
The cyclic group permits reversal, used here to orient the two generators.
These choices put the two quartic trace arguments into their required order.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.QuarticTrace

open QuarticFourier

private theorem order_klein (R : Fin 4 → Fin 4 → Prop) (total : ∀ i j, R i j ∨ R j i) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = 0 ∧
      (∀ i j, π (quarticMul false i j) = quarticMul false (π i) (π j)) ∧
      R (π 1) (π 2) ∧ R (π 2) (π 3) := by
  rcases total 1 2 with a | a
  · rcases total 2 3 with b | b
    · exact ⟨Equiv.refl _, rfl, fun _ _ => rfl, a, b⟩
    rcases total 1 3 with c | c
    · exact ⟨Equiv.swap 2 3, rfl, by decide, c, b⟩
    · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 2 3), rfl, by decide, c, a⟩
  · rcases total 1 3 with b | b
    · exact ⟨Equiv.swap 1 2, rfl, by decide, a, b⟩
    rcases total 2 3 with c | c
    · exact ⟨(Equiv.swap 2 3).trans (Equiv.swap 1 2), rfl, by decide, c, b⟩
    · exact ⟨Equiv.swap 1 3, rfl, by decide, c, a⟩

variable {G : Type*} [Group G]

private theorem powers (w : Fin 4 ≃ G) (base : w 0 = 1)
    (law : ∀ i j, w (i + j) = w i * w j) (i : Fin 4) :
    w i = w 1 ^ i.val := by
  fin_cases i <;> norm_num [pow_succ, base, ← law]

/-- Number a quartic orbit at the identity. In the Klein case order by increasing
weight, breaking ties by decreasing trace parameter. In the cyclic case put the
generator of larger trace parameter first. -/
theorem enumeration (size : Nat.card G = 4) (q α : G → ℝ)
    (low : ∀ x, q 1 ≤ q x) (inj : Function.Injective α) :
    ∃ w : Fin 4 ≃ G, w 0 = 1 ∧
      (((∀ i j, w (quarticMul false i j) = w i * w j) ∧ (∀ g : G, g ^ 2 = 1) ∧
        (q (w 0) ≤ q (w 1) ∧ q (w 1) ≤ q (w 2) ∧ q (w 2) ≤ q (w 3)) ∧
        (q (w 2) = q (w 3) → α (w 3) < α (w 2))) ∨
      ((∀ i j, w (i + j) = w i * w j) ∧ (∀ i, w i = w 1 ^ i.val) ∧
        α (w 3) < α (w 1))) := by
  obtain ⟨b, e, base, law⟩ := numbered_group size
  cases b
  · let R (i j : Fin 4) := q (e i) < q (e j) ∨
      (q (e i) = q (e j) ∧ α (e j) ≤ α (e i))
    have total (i j) : R i j ∨ R j i := by
      rcases lt_trichotomy (q (e i)) (q (e j)) with h | h | h
      · exact .inl (.inl h)
      · rcases le_total (α (e j)) (α (e i)) with d | d
        · exact .inl (.inr ⟨h, d⟩)
        · exact .inr (.inr ⟨h.symm, d⟩)
      · exact .inr (.inl h)
    obtain ⟨π, zero, mul, a, c⟩ := order_klein R total
    let w := π.trans e
    have unit : w 0 = 1 := (congrArg e zero).trans base
    have ordered {i j} (h : R i j) : q (e i) ≤ q (e j) :=
      h.elim (·.le) (fun h => h.1.le)
    refine ⟨w, unit, .inl ⟨fun i j => (congrArg e (mul i j)).trans (law _ _), ?_,
      ⟨by rw [unit]; apply low, ordered a, ordered c⟩, ?_⟩⟩
    · intro g
      obtain ⟨i, rfl⟩ := e.surjective g
      rw [sq, ← law, show quarticMul false i i = 0 by fin_cases i <;> rfl, base]
    · intro tie
      exact (c.resolve_left (not_lt.mpr tie.ge)).2.lt_of_ne
        (fun he => (by decide : (3 : Fin 4) ≠ 2) (w.injective (inj he)))
  · have ne : α (e 3) ≠ α (e 1) := (inj.comp e.injective).ne (by decide)
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨e, base, .inr ⟨law, powers e base law, h⟩⟩
    · let π := Equiv.swap (1 : Fin 4) 3
      have rev : ∀ i j, π (i + j) = π i + π j := by unfold π; decide
      let w := π.trans e
      have unit : w 0 = 1 := base
      have mul (i j) : w (i + j) = w i * w j :=
        (congrArg e (rev i j)).trans (law _ _)
      exact ⟨w, unit, .inr ⟨mul, powers w unit mul, h⟩⟩

end CatLib.RankFive.QuarticTrace
