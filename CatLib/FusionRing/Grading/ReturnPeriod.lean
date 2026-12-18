/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:16:34 +08:00
-/
module

public import CatLib.FusionRing.Grading.ImprimitivityIndex
public import CatLib.FusionRing.FusionSupport
public import Mathlib.NumberTheory.FrobeniusNumber

/-! # Return periods of arbitrary positive elements of a fusion ring -/

@[expose] public section
noncomputable section
open scoped Classical
namespace CatLib.BasedRingData
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
    (hu : B.IsUnital) {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i)
local notation "b" => B.basis
/-- GCD of all degrees in which the unit occurs. -/
def returnPeriod (y : A) : ℕ := Nat.setGcd {n : ℕ | B.tau (y ^ n) ≠ 0}

local notation "p" => B.returnPeriod x
local notation "D" => B.fpDim x

omit [Fintype I] in
theorem period_dvd {n : ℕ} (h : B.tau (x^n) ≠ 0) : (p) ∣ n :=
  Nat.setGcd_dvd_of_mem h

omit [Fintype I] in
theorem dvd_period {d : ℕ} : d ∣ (p) ↔ ∀ n : ℕ, B.tau (x^n) ≠ 0 → d ∣ n :=
  Nat.dvd_setGcd_iff

include hx in
theorem power_support_of_power {m : ℕ} {i : I} (hi : (b).repr (x^m) i ≠ 0)
    (n : ℕ) {j : I} (hj : (b).repr ((b) i ^ n) j ≠ 0) :
    (b).repr (x ^ (m*n)) j ≠ 0 := by
  induction n generalizing j with
  | zero => simpa using hj
  | succ n ih =>
    change (b).coord j _ ≠ 0 at hj
    rw [pow_succ,← (b).sum_repr ((b) i ^ n),Finset.sum_mul,map_sum] at hj
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [smul_mul_assoc,map_smul,smul_eq_mul] at ha
    rw [Nat.mul_succ]
    exact B.occurs_pow_add hx (ih (j := a) (left_ne_zero_of_mul ha)) hi (right_ne_zero_of_mul ha)

include hu hx in
theorem dual_reachable {m : ℕ} {i : I} (hi : (b).repr (x^m) i ≠ 0) :
    ∃ n : ℕ, (b).repr (x^n) (B.dual i) ≠ 0 := by
  obtain ⟨u,e⟩ := hu
  obtain ⟨n,hn⟩ := B.exists_pos_power_unit_coeff e i
  refine ⟨m*n,B.power_support_of_power hx hi n ?_⟩
  rw [← B.tau_basis_mul,← pow_succ', B.tau_eq_unit_coord e]
  exact hn

include hu hx in
theorem returnPeriod_ne_zero (nz : x ≠ 0) : (p) ≠ 0 := by
  obtain ⟨u,e⟩ := hu
  have hi : ∃ i, (b).repr x i ≠ 0 := by
    by_contra! z
    exact nz ((b).repr.injective (by ext i; rw [z,map_zero]; rfl))
  obtain ⟨i,hi⟩ := hi
  obtain ⟨n,hn⟩ := B.exists_pos_power_unit_coeff e i
  refine ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero n) (B.period_dvd ?_)
  rw [B.tau_eq_unit_coord e]
  simpa using B.power_support_of_power hx (m := 1) (i := i) (by rwa [pow_one]) (n+1) hn

include hu hx in
theorem returns_modEq {m n : ℕ} {i : I} (hi : (b).repr (x^m) i ≠ 0)
    (hj : (b).repr (x^n) i ≠ 0) : m ≡ n [MOD (p)] := by
  obtain ⟨l,hl⟩ := B.dual_reachable hu hx hi
  obtain ⟨u,e⟩ := hu
  have h (r : ℕ) (hr : (b).repr (x^r) i ≠ 0) : r + l ≡ 0 [MOD (p)] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply B.period_dvd
    rw [B.tau_eq_unit_coord e]
    exact B.occurs_pow_add hx hr hl ((B.coeff_dual_unit e i).trans_ne one_ne_zero)
  exact Nat.ModEq.add_right_cancel' l ((h _ hi).trans (h _ hj).symm)

include hu hx in
/-- A phase trivial on all returns gives a function on the entire
basis, extended by zero outside the generated subring. -/
theorem return_phase {z : ℂ} (hz : z ^ (p) = 1) :
    ∃ f : I → ℂ, (∀ i (n : ℕ), (b).repr (x^n) i ≠ 0 → f i = z ^ n) ∧
      ∀ j l, (b).repr (x * (b) j) l ≠ 0 → f l = z * f j := by
  let S (j : I) := ∃ n : ℕ, (b).repr (x^n) j ≠ 0
  let f (j : I) := if h : S j then z ^ h.choose else 0
  have val (i : I) (n : ℕ) (h : (b).repr (x^n) i ≠ 0) : f i = z ^ n := by
    have s : S i := ⟨n,h⟩
    rw [show f i = _ from dite_eq_left s]
    exact pow_eq_pow_of_modEq (B.returns_modEq hu hx s.choose_spec h) hz
  refine ⟨f,val,fun j l he => ?_⟩
  change (b).coord l _ ≠ 0 at he
  rw [← (b).sum_repr x,Finset.sum_mul,map_sum] at he
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [smul_mul_assoc,map_smul,smul_eq_mul] at hi
  have h : (b).repr (x^1) i ≠ 0 := by rw [pow_one]; exact left_ne_zero_of_mul hi
  have hc : B.Occurs i j l := right_ne_zero_of_mul hi
  by_cases sj : S j
  · obtain ⟨n,hn⟩ := sj
    rw [val l _ (B.occurs_pow_add hx h hn hc),val j _ hn,pow_add,pow_one]
  · have sl : ¬ S l := by
      rintro ⟨n,hn⟩
      obtain ⟨m,hm⟩ := B.dual_reachable hu hx h
      exact sj ⟨m+n,B.occurs_pow_add hx hm hn ((B.occurs_left_dual i j l).mp hc)⟩
    simp [f,sj,sl]

end CatLib.BasedRingData
