/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Unitarity of the standard fusion data of the sixteen minimal extensions of the category of
super vector spaces.
-/
public import CatLib.FusionCategory.ModularExtension.Sixteen.CyclicData
public import CatLib.FusionCategory.ModularExtension.Sixteen.KleinData
public import CatLib.Models.TambaraYamagami.Standard

@[expose] public section
/-! # The standard fusion data are unitary -/

namespace CatLib.TensorCategory.Sixteen

open FSymbol TambaraYamagami

section Ising

variable {ξ : ℂ}

/-- The value of the bicharacter of the Ising type. -/
theorem isingChar_apply (a b : Multiplicative (ZMod 2)) :
    isingChar a b = signChar ℂ (a.toAdd * b.toAdd) :=
  rfl

/-- The bicharacter of the Ising type is symmetric. -/
theorem isingChar_symm (a b : Multiplicative (ZMod 2)) : isingChar a b = isingChar b a := by
  rw [isingChar_apply, isingChar_apply, mul_comm]

/-- The bicharacter of the Ising type is non-degenerate. -/
theorem isingChar_injective : Function.Injective isingChar := by
  rw [injective_iff_forall_eq_one]
  intro a ha
  have h := ha (Multiplicative.ofAdd 1)
  rw [isingChar_apply, toAdd_ofAdd, mul_one, signChar_eq_one_iff two_ne_zero] at h
  exact h

/-- The values of the bicharacter of the Ising type are `1` and `-1`. -/
theorem isingChar_eq_one_or (a b : Multiplicative (ZMod 2)) :
    isingChar a b = 1 ∨ isingChar a b = -1 := by
  rw [isingChar_apply]
  have h : ∀ x : ZMod 2, signChar ℂ x = 1 ∨ signChar ℂ x = -1 := by
    intro x
    have hx : x = 0 ∨ x = 1 := by
      revert x
      decide
    rcases hx with rfl | rfl
    · exact Or.inl (AddChar.map_zero_eq_one _)
    · exact Or.inr signChar_one
  exact h _

/-- The inverse of a value of the bicharacter of the Ising type is its conjugate. -/
theorem isingChar_inv_eq_conj (a b : Multiplicative (ZMod 2)) :
    (((isingChar a b)⁻¹ : ℂˣ) : ℂ) = starRingEnd ℂ ((isingChar a b : ℂˣ) : ℂ) := by
  rcases isingChar_eq_one_or a b with h | h <;> rw [h] <;> simp

/-- A complex number with `ξ ^ 8 = -1` has absolute value one. -/
theorem norm_eq_one_of_pow_eight (hξ : ξ ^ 8 = -1) : ‖ξ‖ = 1 := by
  have h16 : ξ ^ 16 = 1 := by
    rw [show ξ ^ 16 = (ξ ^ 8) ^ 2 by ring, hξ]
    norm_num
  exact Complex.norm_eq_one_of_pow_eq_one h16 (by norm_num)

/-- For `ξ ^ 8 = -1` the product of `ξ` and its conjugate is one. -/
theorem mul_conj_of_pow_eight (hξ : ξ ^ 8 = -1) : ξ * starRingEnd ℂ ξ = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eq_one_of_pow_eight hξ, one_pow,
    Complex.ofReal_one]

/-- For `ξ ^ 8 = -1` the fourth power of the conjugate of `ξ` is the opposite of the fourth
power of `ξ`. -/
theorem conj_pow_four_of_pow_eight (hξ : ξ ^ 8 = -1) :
    starRingEnd ℂ ξ ^ 4 = -ξ ^ 4 := by
  have h := mul_conj_of_pow_eight hξ
  have h4 : (ξ * starRingEnd ℂ ξ) ^ 4 = 1 := by rw [h, one_pow]
  linear_combination (starRingEnd ℂ ξ ^ 4) * hξ - ξ ^ 4 * h4

/-- The scalar `τ` of the Ising type is real. -/
theorem conj_isingTau (hξ : ξ ^ 8 = -1) : starRingEnd ℂ (isingTau ξ) = isingTau ξ := by
  have h := mul_conj_of_pow_eight hξ
  have h2 : (ξ * starRingEnd ℂ ξ) ^ 2 = 1 := by rw [h, one_pow]
  have h6 : (ξ * starRingEnd ℂ ξ) ^ 6 = 1 := by rw [h, one_pow]
  have e2 : starRingEnd ℂ ξ ^ 2 = -ξ ^ 6 := by
    linear_combination (starRingEnd ℂ ξ ^ 2) * hξ - ξ ^ 6 * h2
  have e6 : starRingEnd ℂ ξ ^ 6 = -ξ ^ 2 := by
    linear_combination (starRingEnd ℂ ξ ^ 6) * hξ - ξ ^ 2 * h6
  rw [isingTau, map_div₀, map_sub, map_pow, map_pow, map_ofNat, e2, e6]
  ring

/-- The scalar `τ` of the Ising type satisfies `2 τ² = 1`. -/
theorem two_mul_isingTau_sq (hξ : ξ ^ 8 = -1) : 2 * isingTau ξ ^ 2 = 1 := by
  rw [isingTau]
  linear_combination ((ξ ^ 4 - 2) / 2) * hξ

/-- The blocks of F-symbols of the Ising type are unitary: the inverse F-symbols are the
conjugates of the transposed F-symbols. -/
theorem isingFInv_eq_conj (hξ : ξ ^ 8 = -1) (s t u v x y : IsingLabel) :
    fSymbolInv (fun a b => isingChar a b) (isingTau ξ) s t u v y x =
      starRingEnd ℂ (isingF ξ s t u v x y) := by
  have hτ := conj_isingTau hξ
  have hχ := isingChar_inv_eq_conj
  rcases s with _ | s <;> rcases t with _ | t <;> rcases u with _ | u <;> rcases v with _ | v <;>
    rcases x with _ | x <;> rcases y with _ | y <;>
    simp only [isingF, fSymbol, fSymbolInv, map_zero, map_one, map_mul, hτ, hχ,
      apply_ite (starRingEnd ℂ), isingChar_symm, Complex.conj_conj]

/-- The R-symbols of the admissible channels of the Ising type have modulus one. -/
theorem isingR_mul_conj (hξ : ξ ^ 8 = -1) {s t u : IsingLabel}
    (hN : TambaraYamagami.fusion s t u) :
    isingR ξ s t u * starRingEnd ℂ (isingR ξ s t u) = 1 := by
  have h := mul_conj_of_pow_eight hξ
  have h4 := conj_pow_four_of_pow_eight hξ
  have hm : (-ξ ^ 4) * starRingEnd ℂ (-ξ ^ 4) = 1 := by
    rw [map_neg, map_pow, neg_mul_neg, ← mul_pow, h, one_pow]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have e1 : ξ * starRingEnd ℂ ξ ^ 5 = starRingEnd ℂ ξ ^ 4 := by
    rw [show ξ * starRingEnd ℂ ξ ^ 5 = ξ * starRingEnd ℂ ξ * starRingEnd ℂ ξ ^ 4 by ring, h,
      one_mul]
  have e2 : ξ ^ 5 * starRingEnd ℂ ξ = ξ ^ 4 := by
    rw [show ξ ^ 5 * starRingEnd ℂ ξ = ξ * starRingEnd ℂ ξ * ξ ^ 4 by ring, h, one_mul]
  have e3 : ξ ^ 5 * starRingEnd ℂ ξ ^ 5 = 1 := by rw [← mul_pow, h, one_pow]
  have hp : ∀ c : ℂ, c = 1 ∨ c = -1 →
      (ξ + c * ξ ^ 5) / ((Real.sqrt 2 : ℝ) : ℂ) *
        starRingEnd ℂ ((ξ + c * ξ ^ 5) / ((Real.sqrt 2 : ℝ) : ℂ)) = 1 := by
    intro c hc
    have hcc : starRingEnd ℂ c = c := by
      rcases hc with rfl | rfl <;> simp
    have hc2 : c * c = 1 := by
      rcases hc with rfl | rfl <;> norm_num
    rw [map_div₀, map_add, map_mul, map_pow, Complex.conj_ofReal, hcc, div_mul_div_comm, hs2]
    have key : (ξ + c * ξ ^ 5) * (starRingEnd ℂ ξ + c * starRingEnd ℂ ξ ^ 5) = 2 := by
      calc (ξ + c * ξ ^ 5) * (starRingEnd ℂ ξ + c * starRingEnd ℂ ξ ^ 5)
          = ξ * starRingEnd ℂ ξ + c * (ξ * starRingEnd ℂ ξ ^ 5) + c * (ξ ^ 5 * starRingEnd ℂ ξ) +
            c * c * (ξ ^ 5 * starRingEnd ℂ ξ ^ 5) := by ring
        _ = 2 := by
          rw [h, e1, e2, e3, h4, hc2]
          ring
    rw [key]
    norm_num
  rcases s with _ | a <;> rcases t with _ | b
  · -- `σ ⊗ σ`
    rcases u with _ | c
    · exact absurd rfl hN
    · by_cases hc : c = 1
      · have e : isingR ξ none none (some c) = (ξ + (-1) * ξ ^ 5) / ((Real.sqrt 2 : ℝ) : ℂ) := by
          rw [isingR, ite_eq_left hc]
          ring
        rw [e]
        exact hp (-1) (Or.inr rfl)
      · have e : isingR ξ none none (some c) = (ξ + 1 * ξ ^ 5) / ((Real.sqrt 2 : ℝ) : ℂ) := by
          rw [isingR, ite_eq_right hc]
          ring
        rw [e]
        exact hp 1 (Or.inl rfl)
  · -- `σ ⊗ b`
    have hu : u = none := hN
    subst hu
    by_cases hb : b = 1
    · rw [isingR, ite_eq_left hb, map_one, mul_one]
    · rw [isingR, ite_eq_right hb]
      exact hm
  · -- `a ⊗ σ`
    have hu : u = none := hN
    subst hu
    by_cases ha : a = 1
    · rw [isingR, ite_eq_left ha, map_one, mul_one]
    · rw [isingR, ite_eq_right ha]
      exact hm
  · -- `a ⊗ b`
    have hu : u = some (a * b) := hN
    subst hu
    rw [isingR, ite_eq_left rfl]
    split_ifs <;> simp

end Ising

end CatLib.TensorCategory.Sixteen
