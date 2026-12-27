/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Dehornoy/Proofs/WordProblem.
-/
module

public import CatLib.BraidGroup.Order
public import CatLib.BraidGroup.Dehornoy
public import CatLib.BraidGroup.LeftOrders
public import CatLib.BraidGroup.SignAlgorithm

@[expose] public section

/-!
# The word problem of the braid groups through the Dehornoy ordering: proof

The order clauses and the trichotomy are taken from the proofs of Dehornoy's theorem and of the
left-orderability of the braid groups. The algorithm is the sign function
`CatLib.ArtinBraid.dehornoySign`: it evaluates Artin's action of the braid word on the generators
`x_0, …, x_{n-1}` of a free group by substitution and free reduction, looks for the first
generator that is moved, and answers according to the last letter of the reduced word of its
image. It is primitive recursive, and its three values are matched with the three cases of the
trichotomy by Larue's lemma.
-/

namespace CatLib.ArtinBraid

namespace GroupOn

/-- The sign function `dehornoySign` decides which case of the trichotomy holds for the braid of
a word, as soon as the trichotomy holds for that braid. -/
theorem dehornoySign_spec {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (h : ((mk n (FreeGroup.mk w)).IsSigmaPositive ∧ ¬(mk n (FreeGroup.mk w)).IsSigmaNegative ∧
        mk n (FreeGroup.mk w) ≠ 1) ∨
      (¬(mk n (FreeGroup.mk w)).IsSigmaPositive ∧ (mk n (FreeGroup.mk w)).IsSigmaNegative ∧
        mk n (FreeGroup.mk w) ≠ 1) ∨
      (¬(mk n (FreeGroup.mk w)).IsSigmaPositive ∧ ¬(mk n (FreeGroup.mk w)).IsSigmaNegative ∧
        mk n (FreeGroup.mk w) = 1)) :
    (dehornoySign n (w.map (Prod.map Fin.val id)) = 0 ↔ mk n (FreeGroup.mk w) = 1) ∧
      (dehornoySign n (w.map (Prod.map Fin.val id)) = 1 ↔
          (mk n (FreeGroup.mk w)).IsSigmaPositive) ∧
        (dehornoySign n (w.map (Prod.map Fin.val id)) = -1 ↔
            (mk n (FreeGroup.mk w)).IsSigmaNegative) ∧
          (dehornoySign n (w.map (Prod.map Fin.val id)) = 0 ↔
            ¬(mk n (FreeGroup.mk w)).IsSigmaPositive ∧
              ¬(mk n (FreeGroup.mk w)).IsSigmaNegative) := by
  rcases h with ⟨hp, hn, h1⟩ | ⟨hp, hn, h1⟩ | ⟨hp, hn, h1⟩
  · obtain ⟨i, w', ⟨hpos, hneg, hge⟩, hw'⟩ := isSigmaPositive_iff_exists_mk.1 hp
    rw [dehornoySign_eq_one hge hpos hneg hw']
    exact ⟨iff_of_false (by decide) h1, iff_of_true rfl hp, iff_of_false (by decide) hn,
      iff_of_false (by decide) fun h => h.1 hp⟩
  · obtain ⟨i, w', ⟨hpos, hneg, hge⟩, hw'⟩ := isSigmaPositive_iff_exists_mk.1 hn
    rw [dehornoySign_eq_neg_one hge hpos hneg hw']
    exact ⟨iff_of_false (by decide) h1, iff_of_false (by decide) hp, iff_of_true rfl hn,
      iff_of_false (by decide) fun h => h.2 hn⟩
  · rw [dehornoySign_eq_zero h1]
    exact ⟨iff_of_true rfl h1, iff_of_false (by decide) hp, iff_of_false (by decide) hn,
      iff_of_true rfl ⟨hp, hn⟩⟩

/-- The Dehornoy ordering solves the word problem of the braid groups, by a computable function.

Route: the source gives no proof; it refers to the monograph of Dehornoy, Dynnikov, Rolfsen and
Wiest, where the word problem is solved by handle reduction of braid words. The order clauses and
the trichotomy are `CatLib.ArtinBraid.GroupOn.dehornoyLT_isStrictTotalOrder` and
`CatLib.ArtinBraid.GroupOn.sigma_trichotomy` (Property A by Larue's free-group argument, Property C by
handle reduction in a finite set of divisors of a power of Garside's half twist). Departure: the
algorithm exhibited is not handle reduction. It is the sign function `CatLib.ArtinBraid.dehornoySign`, which
computes Artin's action of the word on a free group by substitution and free reduction and reads the
answer off the first generator that is moved: its values on trivial, `σ`-positive and `σ`-negative
braids are `CatLib.ArtinBraid.GroupOn.dehornoySign_eq_zero`, `CatLib.ArtinBraid.GroupOn.dehornoySign_eq_one` and
`CatLib.ArtinBraid.GroupOn.dehornoySign_eq_neg_one`, which rest on Larue's lemma
`CatLib.ArtinBraid.getLast?_toWord_prod_artinLetter`; it is primitive recursive (`CatLib.ArtinBraid.primrec₂_dehornoySign`),
so computable (`CatLib.ArtinBraid.computable₂_dehornoySign`); and the trichotomy turns the three values into the
three cases (`CatLib.ArtinBraid.GroupOn.dehornoySign_spec`). -/
theorem dehornoy_word_problem :
    (∀ n : ℕ,
        IsStrictTotalOrder (GroupOn n) DehornoyLT ∧
          (∀ α β β' : GroupOn n, DehornoyLT β β' → DehornoyLT (α * β) (α * β')) ∧
            (∀ β : GroupOn n, DehornoyLT 1 β ↔ β.IsSigmaPositive) ∧
              ∀ β : GroupOn n,
                (β = 1 ∧ ¬β.IsSigmaPositive ∧ ¬β.IsSigmaNegative) ∨
                  (β ≠ 1 ∧ β.IsSigmaPositive ∧ ¬β.IsSigmaNegative) ∨
                    (β ≠ 1 ∧ ¬β.IsSigmaPositive ∧ β.IsSigmaNegative)) ∧
      ∃ f : ℕ → List (ℕ × Bool) → ℤ,
        Computable₂ f ∧
          ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (β : GroupOn n),
            (w.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod = β →
              (f n (w.map (Prod.map Fin.val id)) = 0 ↔ β = 1) ∧
                (f n (w.map (Prod.map Fin.val id)) = 1 ↔ β.IsSigmaPositive) ∧
                  (f n (w.map (Prod.map Fin.val id)) = -1 ↔ β.IsSigmaNegative) ∧
                    (f n (w.map (Prod.map Fin.val id)) = 0 ↔
                      ¬β.IsSigmaPositive ∧ ¬β.IsSigmaNegative) := by
  refine ⟨fun n => ⟨(dehornoyLT_isStrictTotalOrder n).1,
    (dehornoyLT_isStrictTotalOrder n).2.1, fun β => ?_, fun β => ?_⟩,
    dehornoySign, computable₂_dehornoySign, fun n w β hβ => ?_⟩
  · rw [DehornoyLT, inv_one, one_mul]
  · rcases sigma_trichotomy n β with ⟨hp, hn, h1⟩ | ⟨hp, hn, h1⟩ | ⟨hp, hn, h1⟩
    · exact Or.inr (Or.inl ⟨h1, hp, hn⟩)
    · exact Or.inr (Or.inr ⟨h1, hp, hn⟩)
    · exact Or.inl ⟨h1, hp, hn⟩
  · rw [← mk_mk_eq_prod] at hβ
    subst hβ
    exact dehornoySign_spec w (sigma_trichotomy n _)

/-- The Dehornoy order is left invariant and fails right invariance
as soon as there are adjacent Artin generators. -/
theorem dehornoy_not_right_invariant {n : ℕ} (hn : 3 ≤ n) :
    ∃ a b d : GroupOn n, DehornoyLT a b ∧ ¬ DehornoyLT (a * d) (b * d) := by
  have := (dehornoyLT_isStrictTotalOrder n).1
  exact not_right_invariant hn DehornoyLT (dehornoyLT_isStrictTotalOrder n).2.1

end GroupOn
end CatLib.ArtinBraid
