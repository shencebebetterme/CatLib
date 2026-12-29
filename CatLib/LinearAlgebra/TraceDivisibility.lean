/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:29:31 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceRootsOfUnity
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-! # Divisibility of dimensions from vanishing power traces

For a finite-order endomorphism, Fourier inversion recovers its eigenvalue
multiplicities. If the power traces vanish off multiples of a divisor of
the period, these multiplicities repeat in equal blocks. For an operator
whose power of two is minus the identity, cyclotomic control of the traces
gives such vanishing by a change of winding.

This is the linear algebra in the proof of Lemma 4.2 of *Grothendieck rings
of complex fusion categories: rank 5* (Hexagon 2611.00986v3), at two.
-/

@[expose] public section

namespace Module.End
open Finset

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {E : Module.End K V}

omit [CharZero K] in
/-- Inversion of the finite Fourier series of power traces. Multiplication
by the period avoids a denominator in the reconstruction formula. -/
theorem finrank_eigenspace_mul_eq_sum_trace {M : ℕ} (hM : 0 < M)
    {ζ : K} (root : IsPrimitiveRoot ζ M) (period : E ^ M = 1) {i : ℕ} (hi : i < M) :
    (finrank K (E.eigenspace (ζ ^ i)) : K) * M =
      ∑ j ∈ range M, LinearMap.trace K V (E ^ j) * (ζ ^ i)⁻¹ ^ j := by
  have nz := pow_ne_zero i (root.ne_zero hM.ne')
  simp only [trace_pow_eq_sum_of_pow_eq_one hM root period, Finset.sum_mul,
    mul_assoc, pow_mul, ← mul_pow]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [nz, mul_comm]
  intro k hk ne
  have diff : ζ ^ k * (ζ ^ i)⁻¹ ≠ 1 := by
    intro eq
    exact ne (root.pow_inj (mem_range.mp hk) hi ((mul_inv_eq_one₀ nz).mp eq))
  have powers (a : ℕ) : (ζ ^ a) ^ M = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, root.pow_eq_one, one_pow]
  rw [← Finset.mul_sum, geom_sum_eq diff, mul_pow, inv_pow, powers, powers]
  simp

private theorem periodic_sum {d r : ℕ} (f : ℕ → ℕ)
    (periodic : ∀ k < d, ∀ i < r, f (k*r+i) = f i) :
    ∑ i ∈ range (d*r), f i = d * ∑ i ∈ range r, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, sum_range_add, ih (fun k hk => periodic k (by omega)), Nat.succ_mul]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => periodic d (by omega) i (mem_range.mp hi))

/-- If the period is `d*r` and only multiples of `d` can have nonzero
trace, the dimension is a multiple of `d`. -/
theorem dvd_finrank_of_trace_pow_zero {d r : ℕ} (pos : 0 < d*r)
    {ζ : K} (root : IsPrimitiveRoot ζ (d*r)) (period : E ^ (d*r) = 1)
    (vanish : ∀ j : ℕ, ¬ d ∣ j → LinearMap.trace K V (E ^ j) = 0) :
    d ∣ finrank K V := by
  let f (i : ℕ) := finrank K (E.eigenspace (ζ ^ i))
  have total : finrank K V = ∑ i ∈ range (d*r), f i := by
    have eq := trace_pow_eq_sum_of_pow_eq_one pos root period 0
    simp only [pow_zero, LinearMap.trace_one, mul_zero, mul_one] at eq
    exact_mod_cast eq
  rw [total]
  refine ⟨∑ i ∈ range r, f i, periodic_sum f ?_⟩
  intro k hk i hi
  have bound : k*r+i < d*r := by
    have u := Nat.mul_le_mul_right r (show k+1 ≤ d from hk)
    rw [Nat.succ_mul] at u
    omega
  have neq : ((d*r:ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  apply Nat.cast_injective (R := K)
  apply mul_right_cancel₀ neq
  unfold f
  rw [finrank_eigenspace_mul_eq_sum_trace pos root period bound,
    finrank_eigenspace_mul_eq_sum_trace pos root period (by omega : i < d*r)]
  apply sum_congr rfl
  intro j _
  by_cases dvd : d ∣ j
  · obtain ⟨l, rfl⟩ := dvd
    have one : (ζ ^ (k*r)) ^ (d*l) = 1 := by
      rw [← pow_mul, show k*r*(d*l) = d*r*(k*l) by ring, pow_mul, root.pow_eq_one, one_pow]
    rw [inv_pow, inv_pow, pow_add, mul_pow, one, one_mul]
  · rw [vanish j dvd, zero_mul, zero_mul]

/-- At a power of two, the negative full turn forces all power traces
outside multiples of `2^(n-v)` to vanish. Here `v` is the exponent of two
in the period defining the trace field. -/
theorem trace_pow_zero_of_two_pow_eq_neg_one {n v b : ℕ}
    (odd : Odd b) (turn : E ^ (2^n) = -1)
    (j : ℕ) (off : ¬ 2^(n-v) ∣ j)
    (mem : LinearMap.trace K V (E ^ j) ∈
      IntermediateField.adjoin ℚ {w : K | w ^ (2^v*b) = 1}) :
    LinearMap.trace K V (E ^ j) = 0 := by
  obtain ⟨k,c,hc,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show j ≠ 0 from
    fun h => off (h ▸ dvd_zero _))
  have lt : k < n-v := by
    by_contra! le
    exact off ((Nat.pow_dvd_pow 2 le).trans ⟨c,eq⟩)
  let a := 2^(n-k)*b+1
  have ha : a ≡ 1 [MOD 2^v*b] := by
    have div := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (show v ≤ n-k by omega)) b
    exact (Nat.modEq_zero_iff_dvd.mpr div).add_right 1
  have oddA : Odd a := by
    have dv : 2 ∣ 2^(n-k) := dvd_pow_self _ (by omega)
    obtain ⟨w,hw⟩ := dv.trans (dvd_mul_right (2^(n-k)) b)
    exact ⟨w,by dsimp [a];rw [hw]⟩
  have full : E ^ (2^(n+1)) = 1 := by
    rw [pow_succ, pow_mul, turn, neg_sq, one_pow]
  have period : E ^ (2^(n+1)*(2^v*b)) = 1 := by rw [pow_mul, full, one_pow]
  have fixed := trace_pow_mul_eq_of_modEq_one period ha
    (oddA.coprime_two_right.pow_right (n+1)) j mem
  have index : a*j = 2^n*(b*c)+j := by
    have combine : 2^(n-k)*2^k = (2:ℕ)^n := by
      rw [←pow_add,Nat.sub_add_cancel (by omega)]
    dsimp [a]
    rw [add_mul,one_mul,eq,mul_mul_mul_comm,combine]
  rw [index, pow_add, pow_mul, turn, (odd.mul hc).neg_one_pow, neg_mul, one_mul, map_neg] at fixed
  exact neg_eq_self.mp fixed

/-- A negative full turn on a finite-dimensional space forces the dimension
to have large two-part, uniformly for a given cyclotomic trace field. -/
theorem two_pow_dvd_finrank_of_trace_mem [IsAlgClosed K] {n v b : ℕ}
    (odd : Odd b) (turn : E ^ (2^n) = -1)
    (mem : ∀ j : ℕ, LinearMap.trace K V (E ^ j) ∈
      IntermediateField.adjoin ℚ {w : K | w ^ (2^v*b) = 1}) :
    2^(n-v) ∣ finrank K V := by
  by_cases lt : n ≤ v
  · rw [Nat.sub_eq_zero_of_le lt,pow_zero]
    exact one_dvd _
  have M : 2^(n-v)*2^(v+1) = (2:ℕ)^(n+1) := by
    rw [←pow_add,show n-v+(v+1)=n+1 by omega]
  have pos : 0 < (2:ℕ)^(n-v)*2^(v+1) := by rw [M]; exact pow_pos (by decide) _
  let : NeZero ((2:ℕ)^(n-v)*2^(v+1)) := ⟨pos.ne'⟩
  obtain ⟨ζ,root⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K ((2:ℕ)^(n-v)*2^(v+1))
  apply dvd_finrank_of_trace_pow_zero pos root (E := E)
  · rw [M,pow_succ,pow_mul,turn,neg_sq,one_pow]
  · exact fun j off => trace_pow_zero_of_two_pow_eq_neg_one odd turn j off (mem j)

end Module.End
