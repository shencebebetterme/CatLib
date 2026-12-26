/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Models.SlTwo.ADE.Matrices
public import CatLib.Models.SlTwo.ADE.SineMatrix

@[expose] public section
/-! # From the sine kernel at height `k + 2` to the categorical generators -/

open Finset Matrix
namespace CatLib.SlTwo.Height

theorem sine_apply (k : ℕ) (a b : Weight k) :
    (sineMatrix k).map Complex.ofReal a b =
      ((Real.sqrt (2 / (k + 2)) *
        sn (k + 2) (((a + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ)) : ℝ) : ℂ) := by
  simp [sineMatrix_def, sn, mul_assoc]

/-- The categorical twist tests the square of the shifted weight modulo
four times the height. -/
theorem twist_eq_iff (k : ℕ) (a b : Weight k) :
    twist k a = twist k b ↔
      (a + 1 : ℕ) * (a + 1) ≡ (b + 1) * (b + 1) [MOD 4 * (k + 2)] := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  simp only [twist_def, Complex.exp_eq_exp_iff_exists_int,
    Nat.modEq_iff_dvd]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    have h : ((((a : ℕ) : ℂ) + 1) ^ 2 - (((b : ℕ) : ℂ) + 1) ^ 2 - 4 * (k + 2) * t) = 0 := by
      field_simp at ht
      linear_combination ht
    have h' : (((a : ℕ) : ℤ) + 1) ^ 2 - (((b : ℕ) : ℤ) + 1) ^ 2 - 4 * ((k : ℤ) + 2) * t = 0 := by
      exact_mod_cast h
    push_cast; linear_combination -h'
  · rintro ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    push_cast at ht ⊢
    have h : ((((b : ℕ) : ℂ) + 1) * ((b : ℕ) + 1) - ((((a : ℕ) : ℂ) + 1) * ((a : ℕ) + 1))) =
        4 * ((k : ℂ) + 2) * t := by exact_mod_cast congrArg (fun x : ℤ => (x : ℂ)) ht
    field_simp
    linear_combination -h

/-- A solution in shifted weights satisfies the CatLib ribbon equations. -/
theorem invariant_toMatrix {k : ℕ} {z : ℕ → ℕ → ℤ} (h : IsInvariant (k + 2) z) :
    SlTwo.IsInvariant k (toMatrix k z) := by
  apply (sine_invariant_iff k _).mp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (h.nonneg (a + 1) (b + 1))
    exact ⟨m, by simp [toMatrix, hm]⟩
  · simp [toMatrix, h.vacuum]
  · have s : (sineMatrix k).map Complex.ofReal = Matrix.of fun a b : Fin (k + 1) =>
        ((Real.sqrt (2 / (k + 2)) *
          Real.sin (Real.pi * (((a : ℕ) + 1) * ((b : ℕ) + 1)) / (k + 2)) : ℝ) : ℂ) := by
      ext i j
      rw [Matrix.map_apply, Matrix.of_apply, sineMatrix_def, mul_assoc Real.pi]
    rw [s]
    exact (toMatrix_commute_sine h _).symm
  · intro a b hne
    apply (twist_eq_iff k a b).mpr
    apply h.sq_modEq _ _ (by omega) (by omega) (by omega) (by omega)
    exact fun he => hne (by simp [toMatrix, he])

/-- Every physical invariant restricts to a nonnegative integer solution
on the shifted labels. -/
theorem of_invariant {k : ℕ} {Z : Matrix (Weight k) (Weight k) ℂ}
    (h : SlTwo.IsInvariant k Z) :
    ∃ z, IsInvariant (k + 2) z ∧ Z = toMatrix k z := by
  choose f hf using h.multiplicity
  let z : ℕ → ℕ → ℤ := fun a b =>
    if hab : (0 < a ∧ a < k + 2) ∧ (0 < b ∧ b < k + 2) then
      (f ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ : ℤ) else 0
  have hz : ∀ a b : Fin (k + 1), (z (a + 1) (b + 1) : ℂ) = Z a b := by
    intro a b
    simp only [z]
    rw [dite_eq_left (by omega), hf]
    simp
  refine ⟨z, ⟨fun a b => ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [z]; split_ifs <;> positivity
  · have := hz 0 0
    rw [h.vacuum] at this
    simpa using this
  · intro a b ha₀ ha hb₀ hb hne
    obtain ⟨a', rfl⟩ : ∃ a' : Fin (k + 1), (a' : ℕ) + 1 = a :=
      ⟨⟨a - 1, by omega⟩, by simp; omega⟩
    obtain ⟨b', rfl⟩ : ∃ b' : Fin (k + 1), (b' : ℕ) + 1 = b :=
      ⟨⟨b - 1, by omega⟩, by simp; omega⟩
    apply (twist_eq_iff k a' b').mp
    apply h.twist
    rw [← hz]
    exact_mod_cast hne
  · intro a b ha₀ ha hb₀ hb
    obtain ⟨a', rfl⟩ : ∃ a' : Fin (k + 1), (a' : ℕ) + 1 = a :=
      ⟨⟨a - 1, by omega⟩, by simp; omega⟩
    obtain ⟨b', rfl⟩ : ∃ b' : Fin (k + 1), (b' : ℕ) + 1 = b :=
      ⟨⟨b - 1, by omega⟩, by simp; omega⟩
    have := congrFun (congrFun ((sine_invariant_iff k Z).mpr h).commute.eq a') b'
    simp only [Matrix.mul_apply, sine_apply, ← hz] at this
    rw [sum_shift k (fun c => ((Real.sqrt (2 / (k + 2)) *
        sn (k + 2) (((a' + 1 : ℕ) : ℤ) * (c : ℤ)) : ℝ) : ℂ) * (z c (b' + 1) : ℂ)),
      sum_shift k (fun c => (z (a' + 1) c : ℂ) * ((Real.sqrt (2 / (k + 2)) *
        sn (k + 2) ((c : ℤ) * ((b' + 1 : ℕ) : ℤ)) : ℝ) : ℂ))] at this
    have hs : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := by positivity
    refine mul_left_cancel₀ hs ?_
    rw [mul_sum, mul_sum]
    apply Complex.ofReal_injective
    push_cast at this ⊢
    refine Eq.trans ?_ (this.trans ?_) <;> exact sum_congr rfl fun c _ => by ring
  · ext a b; exact (hz a b).symm

end CatLib.SlTwo.Height
