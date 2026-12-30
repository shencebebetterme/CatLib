/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:51:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HigherAdjoint

/-! # Higher quantum Serre relations on divided powers

The twisted Leibniz rule extends the ordinary Serre relation to a
bound for the iterated adjoint on every power. Divide by the quantum
factorials on the generic fiber and then specialize an identity with
Laurent coefficients. No factorial in the special fiber is cancelled.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Finset
set_option backward.isDefEq.respectTransparency false

section Algebra
variable {k R : Type*} [Field k] [Ring R] [Algebra k R] (q : kˣ) (a b : ℤ) (x y z : R)

private theorem adString_first (r : ℕ) : adString q a x y (r+1) =
    adString q (a+2) x (bracket (weight q a) x y) r := by
  induction r with
  | zero => simp [adString_succ]
  | succ r ih =>
    rw [adString_succ, ih, adString_succ, Nat.cast_succ,
      show a + 2*((r : ℤ)+1) = a+2+2*r by ring]

private theorem bracket_product :
    bracket (weight q (a+b)) x (y*z) =
      bracket (weight q a) x y * z + weight q a • (y * bracket (weight q b) x z) := by
  simp only [bracket, weight_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_smul, mul_assoc]
  abel

private theorem adString_scale (u : k) (r : ℕ) :
    adString q a x (u • y) r = u • adString q a x y r := by
  simpa using adString_smul q a x y 1 u r

private theorem adString_vanish (r : ℕ) : adString q a x 0 r = 0 := by
  simpa only [zero_smul] using adString_scale q a x x 0 r

/-- If two factors have bounded adjoint strings, the string of their
product is bounded by the sum of their lengths. -/
theorem adString_product_zero {a b : ℤ} {y z : R} {m n : ℕ}
    (hy : adString q a x y m = 0) (hz : adString q b x z n = 0)
    (r : ℕ) (hr : m+n ≤ r+1) : adString q (a+b) x (y*z) r = 0 := by
  induction r generalizing a b y z m n with
  | zero =>
    rcases (show m = 0 ∨ n = 0 by omega) with e | e
    · rw [e, adString_zero] at hy
      rw [adString_zero, hy, zero_mul]
    · rw [e, adString_zero] at hz
      rw [adString_zero, hz, mul_zero]
  | succ r ih =>
    cases m with
    | zero => rw [adString_zero] at hy; rw [hy, zero_mul, adString_vanish]
    | succ m =>
      cases n with
      | zero => rw [adString_zero] at hz; rw [hz, mul_zero, adString_vanish]
      | succ n =>
        have u := hy
        have v := hz
        rw [adString_first] at u v
        rw [adString_first, bracket_product, adString_add, adString_scale,
          show a+b+2 = a+2+b by abel, ih u hz (by omega),
          show a+2+b = a+(b+2) by abel, ih hy v (by omega), smul_zero, add_zero]

/-- The ordinary Serre bound scales with the power of the other generator. -/
theorem adString_pow_zero (m : ℕ) (h : serre q m x y = 0) (n r : ℕ) (hr : n*m < r) :
    adString q (-((n*m : ℕ) : ℤ)) x (y^n) r = 0 := by
  induction n generalizing r with
  | zero =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [pow_zero, adString_first]
    simp [bracket, adString_vanish]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.cast_add, neg_add]
    rw [Nat.succ_mul] at hr
    exact adString_product_zero q x (ih _ (Nat.lt_succ_self _)) h r (by omega)

end Algebra

namespace Lusztig
open LaurentPolynomial (T)
variable {k ι : Type*} [Field k] (D : Datum k ι)

private theorem generic_root_pow (s : Half) (i : ι) (n : ℕ) :
    root D s i ^ n = quantumFactorial ((generic D).param i) n • divided D s i n := by
  rw [divided]
  exact (smul_inv_smul₀ (factorial_ne_zero (D.pos i) n) _).symm

private theorem inverse_coefficient (q : Fracˣ) (z r b : ℕ) :
    stringCoeff q (-(-(z : ℤ)) - 2 * ((r : ℤ) - 1)) r b =
      (-weight q ((z : ℤ)-r+1))^b * quantumChoose q r b := by
  rw [stringCoeff, weight_eq, weight_eq,
    show (b : ℤ) * (-(-(z : ℤ)) - 2 * ((r : ℤ) - 1) + r - 1) =
      ((z : ℤ)-r+1)*b by ring, zpow_mul, zpow_natCast, neg_pow ((q : Frac) ^ ((z : ℤ)-r+1))]

/-- Generic expansion using the inverse-parameter order of the adjoint string. -/
theorem divided_adString (s : Half) (i : ι) (z r : ℕ) (f : U (generic D)) :
    adString ((generic D).param i)⁻¹ (-(z : ℤ)) (root D s i) f r =
      quantumFactorial ((generic D).param i) r •
        ∑ b ∈ range (r+1), (-weight ((generic D).param i) ((z : ℤ)-r+1))^b •
          (divided D s i (r-b) * f * divided D s i b) := by
  rw [adString_inv, adString_expansion, Finset.smul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
  rw [inverse_coefficient, generic_root_pow, generic_root_pow, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
  apply congrArg (· • (divided D s i (r-b) * f * divided D s i b))
  rw [mul_assoc, mul_assoc, mul_comm (quantumFactorial _ (_-b)),
    quantumChoose_mul_factorials _ _ b hb', mul_comm]

/-- The higher Serre sum lies in the Laurent form and vanishes there. -/
theorem integral_higherSerre (s : Half) {i j : ι} (hij : i ≠ j) (n r : ℕ)
    (hr : n * D.mult i j < r) :
    ∑ b ∈ range (r+1), (-(T (D.d i * (((n * D.mult i j : ℕ) : ℤ)-r+1)) : Coeff))^b •
      (power D s i (r-b) * power D s j n * power D s i b) = 0 := by
  let u := (generic D).param i
  have hs : serre u⁻¹ (D.mult i j) (root D s i) (root D s j) = 0 := by
    rw [serre_inv]
    cases s
    · exact serre_E (generic D) hij
    · exact serre_F (generic D) hij
  have hz : adString u⁻¹ (-((n * D.mult i j : ℕ) : ℤ)) (root D s i) (divided D s j n) r = 0 := by
    rw [divided, adString_scale, adString_pow_zero u⁻¹ _ _ _ hs n r hr, smul_zero]
  rw [divided_adString] at hz
  have hn : quantumFactorial u r ≠ 0 := factorial_ne_zero (D.pos i) r
  have e := (smul_eq_zero.mp hz).resolve_left hn
  apply (show Function.Injective (integral D).val from Subtype.val_injective)
  rw [map_sum, map_zero, ← e]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul, map_mul, map_mul, ← IsScalarTower.algebraMap_smul Frac,
    map_pow, map_neg, map_local_weight _ _ generic_weight]
  rfl

/-- The specialized higher divided adjoint vanishes above the Serre bound.
This applies to both halves and to arbitrary orders, also at roots of unity. -/
theorem higherSerre (s : Half) {i j : ι} (hij : i ≠ j) (n r : ℕ)
    (hr : n * D.mult i j < r) :
    higherAdjoint D s i (n * D.mult i j) (dp D s j n) r = 0 := by
  have e := congrArg (specialize D) (integral_higherSerre D s hij n r hr)
  simpa only [map_sum, specialize_smul, map_mul, map_pow, map_neg, map_zero,
    map_local_weight _ _ (eval_weight _), higherAdjoint, dp, Datum.param] using e

end Lusztig
end CatLib.QuantumGroup
