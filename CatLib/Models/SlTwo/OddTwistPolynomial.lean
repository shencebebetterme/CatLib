/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Models.SlTwo.OddLoopSpectrum
public import CatLib.Algebra.SpectralIntertwining
public import Mathlib.Algebra.Field.ZMod

/-! # The twist polynomial for odd parameters and recovery at primes
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Bracket
open Polynomial Finset

variable {A : ℂˣ} {m : ℕ}

variable (hA : IsPrimitiveRoot A (2 * (2 * m + 1)))
include hA
variable {B : Type*} [Ring B] [Algebra ℂ B] {x : B}

omit hA in
/-- The twist of the colour `j` at the value of a loop round `j < m` strands, as a polynomial in
the loop. -/
def oddTwistPolynomial (A : ℂˣ) (m : ℕ) : ℂ[X] :=
  Lagrange.interpolate (range m) (loopEigen A) fun j => twistValue A j

/-- The twist polynomial takes the twists as values. -/
theorem eval_oddTwistPolynomial {j : ℕ} (hj : j < m) :
    (oddTwistPolynomial A m).eval (loopEigen A j) = twistValue A j :=
  Lagrange.eval_interpolate_at_node _ (injOn_loopEigen_of_odd hA) (mem_range.2 hj)

variable (hS : aeval x (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) = 0)
  (hC : aeval x (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) = 0)
include hS hC

/-- A uniform period for every evaluated twist. -/
theorem aeval_oddTwistPolynomial_pow : aeval x (oddTwistPolynomial A m) ^ (2 * (2*m+1)) = 1 := by
  refine sub_eq_zero.1 ?_
  rw [← map_pow, ← map_one (aeval (R := ℂ) x), ← map_sub]
  refine aeval_eq_zero_of_eval_loopEigen_of_odd hA hS hC fun j hj => ?_
  have h1 : (A : ℂ) ^ (2 * (2 * m + 1)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
  rw [eval_sub, eval_pow, eval_one, eval_oddTwistPolynomial hA hj, twistValue, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm (j ^ 2 + 2 * j), pow_mul (A : ℂ), h1, one_pow, mul_one,
    Even.neg_one_pow ⟨(2 * m + 1) * j, by ring⟩, sub_self]

/-- The twist is invertible at every odd level. -/
theorem isUnit_aeval_oddTwistPolynomial : IsUnit (aeval x (oddTwistPolynomial A m)) :=
  IsUnit.of_pow_eq_one (aeval_oddTwistPolynomial_pow hA hS hC) (by omega)

/-- If `y`, `z` satisfy with `x` the relations of the curves of a punctured torus, the twist
polynomial of `x` carries `y` to `z`. -/
theorem aeval_oddTwistPolynomial_mul (hm : 1 ≤ m) {y z : B}
    (h₁ : (A : ℂ) • (x * y) - (↑A⁻¹ : ℂ) • (y * x) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • z)
    (h₃ : (A : ℂ) • (z * x) - (↑A⁻¹ : ℂ) • (x * z) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • y) :
    aeval x (oddTwistPolynomial A m) * y = z * aeval x (oddTwistPolynomial A m) := by
  have ha : (A : ℂ) ≠ 0 := A.ne_zero
  have hd : (A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2 ≠ 0 := fun h0 => by
    have h4 : (A : ℂ) ^ 4 = (A : ℂ) ^ 0 := by
      field_simp at h0
      linear_combination h0
    rw [pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h4
    omega
  refine aeval_mul_of_spectral (nonempty_range_iff.2 (by omega)) (injOn_loopEigen_of_odd hA)
    (fun Q hQ => aeval_eq_zero_of_eval_loopEigen_of_odd hA hS hC fun j hj =>
      hQ j (mem_range.2 hj)) _ (by rwa [Units.val_inv_eq_inv_val]) h₁ h₃
    fun i hi j hj c hc h => ?_
  rw [mem_range] at hi hj
  rw [eval_oddTwistPolynomial hA hi, eval_oddTwistPolynomial hA hj]
  simp only [loopEigen_eq, Units.val_inv_eq_inv_val] at hc h
  have hsucc : ∀ k : ℕ,
      twistValue A (k + 1) = -(A : ℂ) ^ (2 * k + 3) * twistValue A k := fun k => by
    rw [twistValue, twistValue, show (k + 1) ^ 2 + 2 * (k + 1) = (2 * k + 3) + (k ^ 2 + 2 * k) by
      ring, pow_add, pow_succ]
    ring
  set u := (A : ℂ) ^ (2 * i + 2) with hu
  set w := (A : ℂ) ^ (2 * j + 2) with hw
  have hu0 : u ≠ 0 := pow_ne_zero _ ha
  have hw0 : w ≠ 0 := pow_ne_zero _ ha
  have hq : (w - u * (A : ℂ) ^ 2) * (w * (u * (A : ℂ) ^ 2) - 1) * (u - w * (A : ℂ) ^ 2) *
      (u * w - (A : ℂ) ^ 2) / (w * u * (A : ℂ) ^ 2) ^ 2 = 0 := by
    have e : ((A : ℂ) * -(w + w⁻¹) - (A : ℂ)⁻¹ * -(u + u⁻¹)) *
        ((A : ℂ) * -(u + u⁻¹) - (A : ℂ)⁻¹ * -(w + w⁻¹)) -
          ((A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 = 0 := by
      linear_combination ((A : ℂ) * -(w + w⁻¹) - (A : ℂ)⁻¹ * -(u + u⁻¹)) * hc +
        ((A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * h
    rw [← e]
    field_simp
    ring
  simp only [div_eq_zero_iff, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff', or_assoc, hu0, hw0, ha,
    false_and, or_false] at hq
  rcases hq with hp | hp | hp | hp
  · obtain rfl : j = i + 1 := by
      rw [hu, hw, ← pow_add, pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hp
      omega
    have hc' : c = -(u * (A : ℂ))⁻¹ := by
      refine mul_left_cancel₀ hd (hc.symm.trans ?_)
      rw [hp]
      field_simp
      ring
    rw [hsucc, hc', show (A : ℂ) ^ (2 * i + 3) = u * A by rw [hu, ← pow_succ]]
    field_simp
  · -- only the two top values pair with themselves
    rw [hu, hw, ← pow_add, ← pow_add, ← pow_zero (A : ℂ), pow_eq_pow_iff hA, Nat.zero_mod,
      ← Nat.dvd_iff_mod_eq_zero] at hp
    have := Nat.le_of_dvd (by omega) hp
    obtain ⟨rfl, hjm⟩ : i = j ∧ j + 1 = m := ⟨by omega, by omega⟩
    have huA : u = -(A : ℂ)⁻¹ := by
      rw [eq_neg_iff_add_eq_zero, hu]
      field_simp
      rw [show (A : ℂ) ^ (2 * i + 2) * (A : ℂ) = (A : ℂ) ^ (2 * m + 1) by
        rw [← pow_succ]; congr 1; omega, pow_half hA, neg_add_cancel, mul_zero]
    have hc' : c = 1 := by
      refine mul_left_cancel₀ hd (hc.symm.trans ?_)
      rw [show w = u from hw.trans hu.symm, huA]
      field_simp
      ring
    rw [hc', mul_one]
  · obtain rfl : i = j + 1 := by
      rw [hu, hw, ← pow_add, pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hp
      omega
    have hc' : c = -(w * (A : ℂ)) := by
      refine mul_left_cancel₀ hd (hc.symm.trans ?_)
      rw [hp]
      field_simp
      ring
    rw [hsucc, hc', show (A : ℂ) ^ (2 * j + 3) = w * A by rw [hw, ← pow_succ]]
    ring
  · rw [hu, hw, ← pow_add, pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hp
    omega

omit hS hC in
/-- At an odd prime parameter, the twists of the first half of the
colours are distinct. -/
theorem injOn_twistValue (hp : (2*m+1).Prime) :
    Set.InjOn (twistValue A) (range m : Finset ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  have hval : ∀ k, twistValue A k = (A : ℂ) ^ ((2 * m + 1) * k + (k ^ 2 + 2 * k)) := fun k => by
    rw [twistValue, pow_add _ ((2 * m + 1) * k), pow_mul (A : ℂ) (2 * m + 1), pow_half hA]
  simp only [hval] at h
  rw [pow_eq_pow_iff hA] at h
  have h' := Nat.ModEq.of_mul_left 2 h
  have hsq : ((i : ZMod (2 * m + 1)) + 1) ^ 2 = ((j : ZMod (2 * m + 1)) + 1) ^ 2 := by
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
    push_cast at h2
    simp only [show (2 * (m : ZMod (2 * m + 1)) + 1) = 0 by
      exact_mod_cast ZMod.natCast_self (2 * m + 1), zero_mul, zero_add] at h2
    linear_combination h2
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h2 | h2
  · have := (ZMod.natCast_eq_natCast_iff' i j (2 * m + 1)).1 (add_right_cancel h2)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · have h3 : ((i + j + 2 : ℕ) : ZMod (2 * m + 1)) = 0 := by push_cast; linear_combination h2
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega

/-- For a prime `r` the twists of the colours below `m` are distinct, so the loop is a polynomial
in its twist. -/
theorem exists_aeval_oddTwistPolynomial (hp : (2 * m + 1).Prime) :
    ∃ P : ℂ[X], aeval (aeval x (oddTwistPolynomial A m)) P = x := by
  have hinj := injOn_twistValue hA hp
  refine ⟨Lagrange.interpolate (range m) (fun j => twistValue A j) (loopEigen A), ?_⟩
  rw [← aeval_comp, ← sub_eq_zero]
  nth_rw 2 [← aeval_X (R := ℂ) x]
  rw [← map_sub]
  refine aeval_eq_zero_of_eval_loopEigen_of_odd hA hS hC fun j hj => ?_
  rw [eval_sub, eval_comp, eval_oddTwistPolynomial hA hj, eval_X,
    Lagrange.eval_interpolate_at_node _ hinj (mem_range.2 hj), sub_self]

end CatLib.SlTwo.Bracket
