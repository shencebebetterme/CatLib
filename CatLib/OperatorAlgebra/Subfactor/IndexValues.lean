/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.Subfactor.DiscreteIndices
public import CatLib.OperatorAlgebra.VonNeumann.IndexBelowFour
public import CatLib.OperatorAlgebra.VonNeumann.IntervalSubfactor

@[expose] public section
/-! # Jones' index theorem for factors of type II₁

The algebraic tower gives the restriction below four. Two-row Wenzl
towers realize the discrete spectrum. An interval construction realizes
the continuous range, with an infinite-index group inclusion for `⊤`. -/

open scoped ENNReal NNReal

namespace VonNeumannAlgebra

universe u

/-- The set of Jones indices realized on Hilbert spaces in universe `u`. -/
def jonesIndices : Set ℝ≥0∞ :=
  {r | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
       (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
       N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M = r}

/-- The discrete series of possible Jones indices. -/
def discreteJonesIndices : Set ℝ≥0∞ :=
  {r | ∃ n : ℕ, 3 ≤ n ∧ r = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2)}

theorem discreteJonesIndices_countable : discreteJonesIndices.Countable := by
  refine (Set.countable_range fun n : ℕ =>
    ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2)).mono ?_
  rintro r ⟨n, -, rfl⟩
  exact ⟨n, rfl⟩

/-- The discrete part of Jones' theorem, including realization. -/
theorem jonesIndices_below_four :
    jonesIndices.{u} ∩ Set.Ico 1 4 = discreteJonesIndices := by
  ext r
  constructor
  · rintro ⟨⟨H, _, _, _, N, M, hN, hM, hNM, rfl⟩, -, h4⟩
    exact jonesIndex_eq_four_mul_cos_sq_of_lt_four N M hN hM hNM h4
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨H, _, _, _, N, M, hN, hM, hNM, _, _, hidx⟩ :=
      exists_hyperfinite_discrete_index.{u} n hn
    exact ⟨⟨H, _, _, _, N, M, hN, hM, hNM, hidx⟩,
      CatLib.Subfactor.ofReal_four_mul_cos_sq_mem_Ico hn⟩

/-- The complete range of Jones indices of type II₁ subfactors. -/
theorem jonesIndex_values :
    jonesIndices.{u} = discreteJonesIndices ∪ Set.Ici 4 := by
  ext r
  constructor
  · rintro ⟨H, _, _, _, N, M, hN, hM, hNM, rfl⟩
    rcases lt_or_ge (jonesIndex N M) 4 with h | h
    · exact Or.inl (jonesIndex_eq_four_mul_cos_sq_of_lt_four N M hN hM hNM h)
    · exact Or.inr h
  · rintro (hd | hc)
    · rw [← jonesIndices_below_four.{u}] at hd
      exact hd.1
    · exact CatLib.PartialTranslation.exists_isIIOneFactor_jonesIndex_eq r hc

/-- Some finite indices are not integers. -/
theorem exists_nonintegral_jonesIndex :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ ∧
         ∀ k : ℕ, jonesIndex N M ≠ k := by
  have h4 : (4 : ℝ≥0∞) ≤ 9 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hr⟩ :=
    CatLib.PartialTranslation.exists_isIIOneFactor_jonesIndex_eq.{u} (9 / 2) h4
  refine ⟨H, i1, i2, i3, N, M, hN, hM, hNM, ?_, fun k hk => ?_⟩
  · rw [hr]
    exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h9 : (9 : ℝ≥0∞) = ((2 * k : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← hk, hr,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have h9' : (9 : ℕ) = 2 * k := by exact_mod_cast h9
  omega

end VonNeumannAlgebra
