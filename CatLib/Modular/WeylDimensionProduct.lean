/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:07:15 +08:00
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # The Weyl product at a root of unity

Index by the positive roots. The arguments `u i` and `d i` are the pairings
of the shifted weight and the Weyl vector respectively with the root `i`.
-/

@[expose] public section
namespace CatLib

open Real
variable {ι : Type*} [Fintype ι]

/-- At level `κ`, the trigonometric form of the product of quantum integers. -/
noncomputable def weylSineProduct (κ : ℝ) (u d : ι → ℝ) : ℝ :=
  ∏ i, sin (π * u i / κ) / sin (π * d i / κ)

/-- The specialized unnormalized quantum integer, with opposite exponents. -/
noncomputable def weylQuantumFactor (κ t : ℝ) : ℂ :=
  Complex.exp ((π * t / κ : ℝ) * Complex.I) -
    Complex.exp (-(π * t / κ : ℝ) * Complex.I)

private theorem factor_sin (κ t : ℝ) :
    weylQuantumFactor κ t = (2 * Complex.I) * (sin (π * t / κ) : ℂ) := by
  unfold weylQuantumFactor
  rw [Complex.exp_ofReal_mul_I, ← Complex.cos_sub_sin_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- In the quotient of products the `2i` factors cancel, including when
some numerator is zero. -/
theorem weylQuantumProduct_eq_sine (κ : ℝ) (u d : ι → ℝ) :
    (∏ i, weylQuantumFactor κ (u i)) / (∏ i, weylQuantumFactor κ (d i)) =
      (weylSineProduct κ u d : ℂ) := by
  simp only [weylSineProduct, Complex.ofReal_prod, Complex.ofReal_div, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [factor_sin, factor_sin, mul_div_mul_left _ _ (by simp)]

private theorem in_alcove {κ u : ℝ} (hk : 0 < κ) (hu : u ∈ Set.Ioo 0 κ) :
    0 < sin (π * u / κ) :=
  sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos hu.1) hk)
    ((div_lt_iff₀ hk).mpr (mul_lt_mul_of_pos_left hu.2 pi_pos))

/-- The only zeros of the Weyl product occur on affine root hyperplanes.
The denominator lies in the open alcove. -/
theorem weylSineProduct_eq_zero_iff {κ : ℝ} (hk : 0 < κ) (u d : ι → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioo 0 κ) :
    weylSineProduct κ u d = 0 ↔ ∃ i, ∃ j : ℤ, u i = j * κ := by
  simp only [weylSineProduct, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    div_eq_zero_iff, fun i => (in_alcove hk (hd i)).ne', or_false, sin_eq_zero_iff]
  refine exists_congr fun i => exists_congr fun j => ?_
  rw [eq_div_iff hk.ne', mul_comm (j : ℝ) π, mul_assoc, mul_right_inj' pi_ne_zero, eq_comm]

/-- Each positive root contributes a positive ratio for shifted weights in
the open alcove. This part needs no restriction on the root lengths. -/
theorem weylSineProduct_pos {κ : ℝ} (hk : 0 < κ) (u d : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Ioo 0 κ) (hd : ∀ i, d i ∈ Set.Ioo 0 κ) :
    0 < weylSineProduct κ u d :=
  Finset.prod_pos fun i _ => div_pos (in_alcove hk (hu i)) (in_alcove hk (hd i))

/-- In the evaluated Weyl formula the two weights can be interchanged
by inverting the Weyl summation variable. Here `e` is the exponential
of the invariant pairing, and `ε` is the determinant sign. -/
theorem alternant_swap {W P F : Type*} [Field F] [Group W] [Fintype W] [MulAction W P]
    (ε : W → F) (e : P → P → F) (hs : ∀ w, ε w⁻¹ = ε w)
    (symm : ∀ x y, e x y = e y x) (inv : ∀ w : W, ∀ x y, e (w • x) (w • y) = e x y)
    (x y : P) : ∑ w, ε w * e (w • x) y = ∑ w, ε w * e (w • y) x := by
  apply Fintype.sum_equiv (Equiv.inv W)
  intro w
  change _ = ε w⁻¹ * e (w⁻¹ • y) x
  rw [hs, symm (w • x), ← inv w (w⁻¹ • y) x, smul_inv_smul]

/-- Once the Weyl character identity and the denominator evaluations are
known, specialization at the Weyl vector gives the root product. This
step works for any exponential pairing, including formal powers of q. -/
theorem quantumDimension_of_weyl {W P F : Type*} [Group W] [Fintype W]
    [MulAction W P] [Field F] (ε : W → F) (e : P → P → F)
    (hs : ∀ w, ε w⁻¹ = ε w) (symm : ∀ x y, e x y = e y x)
    (inv : ∀ w : W, ∀ x y, e (w • x) (w • y) = e x y)
    (ρ μ : P) (f : P → ι → F) (D : F)
    (character : D * (∑ w, ε w * e (w • ρ) ρ) = ∑ w, ε w * e (w • μ) ρ)
    (denom : ∀ x, ∑ w, ε w * e (w • ρ) x = ∏ i, f x i)
    (regular : ∀ i, f ρ i ≠ 0) :
    D = ∏ i, f μ i / f ρ i := by
  rw [Finset.prod_div_distrib, eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => regular i),
    ← denom, ← denom, character]
  exact alternant_swap ε e hs symm inv μ ρ

end CatLib
