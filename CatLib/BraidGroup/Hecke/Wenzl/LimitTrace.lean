/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Wenzl.Trace

@[expose] public section
/-! # The weighted Wenzl trace on the inductive limit -/

open scoped ComplexConjugate ComplexOrder
namespace CatLib.HeckeAlgebra

namespace Wenzl

variable {l k n : ℕ} [NeZero l]

/-- The parameter as the exponential in the usual spelling. -/
theorem exp_eq_root : Complex.exp (2 * Real.pi * Complex.I / l) = root l := root_eq_exp.symm

/-- A proper power of the parameter is not one. -/
theorem root_pow_ne_one {m : ℕ} (hm : 1 ≤ m) (hml : m < l) : root l ^ m ≠ 1 := by
  intro h
  have hv : (m : ZMod l).val = m := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hml]
  have h0 : phase (m : ZMod l) = phase (0 : ZMod l) := by
    rw [phase_eq_root_pow, hv, h, phase_zero]
  have := congrArg ZMod.val (phase_injective h0)
  rw [hv, ZMod.val_zero] at this
  omega

/-- The parameter `z` is `q - η (1 + q)` for `η = (q - q ^ k) / ((1 + q) (1 - q ^ k))`. -/
theorem markovParam_eq (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    markovParam l k = root l -
      (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k)) * (1 + root l) := by
  have h1 := one_add_root_ne_zero hl
  have h2 : 1 - root l ^ k ≠ 0 := sub_ne_zero.2 (root_pow_ne_one hk hkl).symm
  have h3 : root l ^ k - 1 ≠ 0 := sub_ne_zero.2 (root_pow_ne_one hk hkl)
  rw [markovParam]
  field_simp
  ring

/-- The parameter `η` as a quotient of sines. -/
theorem eta_eq_sin (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k)) =
      ((Real.sin (Real.pi * (k - 1 : ℕ) / l) /
        (2 * Real.cos (Real.pi / l) * Real.sin (Real.pi * k / l)) : ℝ) : ℂ) := by
  have h0 : half l ≠ 0 := half_ne_zero
  have hlr : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hs : (Real.sin (Real.pi * k / l) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have := Real.pi_pos
      positivity
    · rw [div_lt_iff₀ (by linarith)]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hkl) Real.pi_pos
  have hone : 1 + root l = half l * (2 * (Real.cos (Real.pi / l) : ℂ)) := by
    have e : ((Real.pi / l : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I / l := by
      push_cast
      ring
    rw [← half_mul_half, Complex.ofReal_cos, Complex.two_cos, half, SlTwo.Height.root, neg_mul, e, Complex.exp_neg,
      mul_add, mul_inv_cancel₀ (Complex.exp_ne_zero _), add_comm]
  have hc : (Real.cos (Real.pi / l) : ℂ) ≠ 0 := fun h => one_add_root_ne_zero hl (by
    rw [hone, h, mul_zero, mul_zero])
  have hsub : root l - root l ^ k =
      -(root l * (half l ^ (k - 1) *
        (2 * Complex.I * (Real.sin (Real.pi * (k - 1 : ℕ) / l) : ℂ)))) := by
    rw [← root_pow_sub_one]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [hone, hsub, ← neg_sub (root l ^ k) 1, root_pow_sub_one, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, ← half_mul_half]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  have := pow_ne_zero j h0
  field_simp

/-- The value on an idempotent. -/
noncomputable def eta (l k : ℕ) [NeZero l] : ℂ :=
  (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k))

/-- Compatible path traces define a functional on the tower limit. -/
noncomputable def limitTrace (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    Limit ℂ (root l - 1) (root l) →ₗ[ℂ] ℂ :=
  Limit.liftLinear _ _ (pathTrace hl k) (fun _ => trace_incl hl hk hkl)

theorem limitTrace_apply (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (x : HeckeAlgebra ℂ (root l - 1) (root l) n) :
    limitTrace hl hk hkl (toLimit _ _ n x) = pathTrace hl k n x := rfl

theorem limitTrace_markov (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    IsMarkovTrace (root l) (limitTrace hl hk hkl) ∧
      limitTrace hl hk hkl (toLimit _ _ 2 (idem (root l) 0)) = eta l k := by
  refine isMarkovTrace_liftLinear _ _ (one_add_root_ne_zero hl) _ (trace_one hl hk hkl)
    (fun _ => trace_incl hl hk hkl) (fun _ => trace_comm hl hk hkl) ?_
  intro m x
  have h := trace_markov hl hk hkl x 1
  rwa [map_one, mul_one, mul_one, markovParam_eq hl hk hkl] at h

/-- Positivity of the path trace on the limit. -/
theorem limit_trace_nonneg (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    (y : Limit ℂ (root l - 1) (root l)) :
    0 ≤ limitTrace hl hk hkl (limitStarAnti (root l) (one_add_root_ne_zero hl)
      (Or.inr root_mul_conj) y * y) := by
  obtain ⟨m, x, rfl⟩ := exists_toLimit_eq _ _ y
  rw [limitStarAnti_toLimit, ← map_mul, limitTrace_apply]
  exact trace_starAnti_mul_self_nonneg hl hk hkl x

/-- **The kernels of the path representations are compatible with the tower.** -/
theorem rep_incl_eq_zero_iff (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) {m : ℕ} (hmn : m ≤ n)
    (x : HeckeAlgebra ℂ (root l - 1) (root l) m) :
    rep hl k n (incl _ _ hmn x) = 0 ↔ rep hl k m x = 0 := by
  rw [← trace_starAnti_mul_self_eq_zero_iff hl hk hkl, conjStar, starAnti_incl, ← map_mul,
    compatible_of_succ _ _ (pathTrace hl k) (fun _ => trace_incl hl hk hkl), trace_starAnti_mul_self_eq_zero_iff hl hk hkl]

end Wenzl

end CatLib.HeckeAlgebra
