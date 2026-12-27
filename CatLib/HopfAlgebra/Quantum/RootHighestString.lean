/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:46:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerStraightening
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Dominance for a highest vector in a finite-dimensional quantum module

If its integral weight at one simple root were negative, straightening
would force the entire lowering string to be nonzero. The toral generator
would then have infinitely many distinct eigenvalues.
-/

@[expose] public section
namespace CatLib.QuantumGroup
open Module.End
set_option backward.isDefEq.respectTransparency false

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem weight_injective {q : kˣ} (h : ∀ d : ℕ, 0 < d → (q:k)^d ≠ 1) :
    Function.Injective (weight q) := by
  have ho : orderOf q = 0 := orderOf_eq_zero_iff'.mpr fun n hn hq =>
    h n hn (by simpa using congrArg Units.val hq)
  intro a b hab
  have := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr (show q ^ a = q ^ b from Units.ext hab)
  simpa [ho, sub_eq_zero] using this

variable (D : Datum k ι) (R : U D →ₐ[k] Module.End k V) (i : ι)
    {x : V} {a : ℤ} (hx : R (K D i) x = weight (D.param i) a • x)
local notation "q" => D.param i

include hx in
theorem Kinv_eigen :
    R (Kinv D i) x = weight q (-a) • x := by
  have e : weight q (-a) • R (K D i) x = x := by
    rw [hx, smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul]
  calc
    _ = R (Kinv D i) (weight q (-a) • R (K D i) x) := congrArg _ e.symm
    _ = _ := by rw [map_smul, ← Module.End.mul_apply, ← map_mul, Kinv_mul_K,
        map_one, Module.End.one_apply]

include hx in
theorem cartanFactor_eigen (n : ℕ) :
    R (Lusztig.cartanFactor D i (-n)) x =
      quantumInteger k q (a - n) • x := by
  rw [Lusztig.cartanFactor, map_smul, map_sub, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hx, Kinv_eigen D R i hx, smul_smul, smul_smul,
    ← weight_add, ← weight_add, ← sub_smul, smul_smul,
    show -(n:ℤ) + a = a - n by omega, show -(-(n:ℤ)) + -a = -(a-n) by omega,
    weight_eq, weight_eq, quantumInteger, Datum.coeff, div_eq_mul_inv, mul_comm]

include hx in
theorem K_on_string (n : ℕ) :
    R (K D i) (R (F D i ^ n) x) =
      weight q (a - 2 * n) • R (F D i ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ← Module.End.mul_apply (R (K D i)),
      ← map_mul, K_mul_F, Datum.w_inv, weight_inv, D.diag, map_smul, map_mul,
      LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, smul_smul, ← weight_add]
    congr 2
    omega

include hx in
/-- The weight at a root where the raising operator kills x is nonnegative. -/
theorem dominant_at [Module.Finite k V] (h : ∀ d : ℕ, 0 < d → (q:k)^d ≠ 1)
    (hn : x ≠ 0) (he : R (E D i) x = 0) : 0 ≤ a := by
  by_contra! ha
  have nz (b : ℤ) (hb : b ≠ 0) : quantumInteger k q b ≠ 0 := by
    rw [quantumInteger, ← weight_eq, ← weight_eq]
    exact div_ne_zero (sub_ne_zero.mpr fun e => hb (by
      have := weight_injective h e
      omega)) (sub_ne_zero.mpr (D.admissible i))
  have hnz (n : ℕ) : R (F D i ^ n) x ≠ 0 := by
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      intro hz
      have hh : R (E D i * F D i ^ (n+1)) x = 0 := by
        rw [map_mul, Module.End.mul_apply, hz, map_zero]
      rw [Lusztig.E_mul_F_pow_succ, map_add, map_smul, map_mul, map_mul,
        LinearMap.add_apply, Module.End.mul_apply, he, map_zero, zero_add,
        LinearMap.smul_apply, Module.End.mul_apply, cartanFactor_eigen D R i hx, map_smul] at hh
      exact smul_ne_zero (nz _ (by omega)) (smul_ne_zero (nz _ (by omega)) ih) hh
  let T := R (K D i)
  let f (n : ℕ) : {c : k // T.HasEigenvalue c} :=
    ⟨weight q (a - 2 * n), hasEigenvalue_of_hasEigenvector
      ⟨mem_eigenspace_iff.mpr (K_on_string D R i hx n), hnz n⟩⟩
  have hf : Function.Injective f := by
    intro n m e
    have hh : a - 2 * n = a - 2 * m := weight_injective h (congrArg Subtype.val e)
    omega
  have : Finite {c : k // T.HasEigenvalue c} := T.finite_hasEigenvalue.to_subtype
  have := Finite.of_injective f hf
  exact not_finite ℕ

end CatLib.QuantumGroup
