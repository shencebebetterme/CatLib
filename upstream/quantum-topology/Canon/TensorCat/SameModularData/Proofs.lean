/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proofs that modular categories are not determined by their modular data.
-/
public import Canon.Lemmas.TensorCat.MignardSchauenburg.Inequivalent
public import Canon.Lemmas.TensorCat.MignardSchauenburg.Model
public import Canon.TensorCat.ModularTensorCategory
public import Mathlib.Basic.Complex.Basic

@[expose] public section
/-! # Modular categories are not determined by their modular data: proofs -/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

open CategoryTheory MonoidalCategory MignardSchauenburg VecG

/-- For every `n` there are a prime `p > 2n`, a group with a frame and, for `i < n`, the centres
for the cocycles of the squares `(i + 1) ^ 2`: pairwise with the same modular data and pairwise
not braided equivalent. -/
theorem exists_inflated_family (n : ℕ) :
    ∃ (p : ℕ) (_ : NeZero p) (G : Type) (_ : Group G) (_ : Finite G)
      (π : G →* Multiplicative (ZMod p)),
      (∀ i j : Fin n, HaveSameModularData ℂ (centerTwist ℂ (inflCocycle π ((i.val + 1) ^ 2)))
        (centerTwist ℂ (inflCocycle π ((j.val + 1) ^ 2)))) ∧
      ∀ i j : Fin n, i ≠ j → ¬ IsBraidedEquivalent ℂ
        (DrinfeldCenter (VecG ℂ (inflCocycle π ((i.val + 1) ^ 2))))
        (DrinfeldCenter (VecG ℂ (inflCocycle π ((j.val + 1) ^ 2)))) := by
  obtain ⟨p, q, G, _, _, hp, hq, hnp, ⟨F⟩⟩ := exists_frame (2 * n + 2)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have hne : ∀ i : Fin n, ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := fun i h => by
    have := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega
  refine ⟨p, inferInstance, G, inferInstance, inferInstance, F.proj,
    fun i j => F.haveSameModularData hp2 (hne i) (hne j), fun i j hij => ?_⟩
  refine F.not_isBraidedEquivalent hp2 (hne j) fun h => hij ?_
  push_cast at h
  refine Fin.ext ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · have h' : ((i.val + 1 : ℕ) : ZMod p) = ((j.val + 1 : ℕ) : ZMod p) := by exact_mod_cast h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · rw [eq_neg_iff_add_eq_zero] at h
    have h' : ((i.val + 1 + (j.val + 1) : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    omega

end TensorCat
