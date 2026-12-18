/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:11:30 +08:00
-/
module

public import CatLib.NumberTheory.IntegralPowerSums
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! # The first nonzero trace of a positive power

Newton's identity has just one nonzero term in this degree. If all the
power traces are algebraic integers, the degree divides that first trace
in the ring of algebraic integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module
open scoped Classical
variable {K : Type*} [Field K] [CharZero K]

private theorem first_sum {ι : Type*} [Fintype ι] (x : ι → K)
    (int : ∀ i, IsIntegral ℤ (x i)) {m : ℕ} (pos : 0 < m)
    (low : ∀ n, 0 < n → n < m → ∑ i, x i ^ n = 0)
    (ne : ∑ i, x i ^ m ≠ 0) :
    m ≤ Fintype.card ι ∧ IsIntegral ℤ ((∑ i, x i ^ m) / (m : K)) := by
  let e := MvPolynomial.eval x
  have p (n : ℕ) : e (MvPolynomial.psum ι K n) = ∑ i, x i ^ n := by
    simp [e,MvPolynomial.psum]
  let s := fun n => ∑ t ∈ Finset.powersetCard n (Finset.univ : Finset ι), ∏ i ∈ t, x i
  have q (n : ℕ) : e (MvPolynomial.esymm ι K n) = s n := by
    simp [e,MvPolynomial.esymm,s]
  have eq := congrArg e (MvPolynomial.psum_eq_mul_esymm_sub_sum ι K m pos)
  simp only [p,q,map_sub,map_sum,map_mul,map_pow,map_natCast,map_neg,map_one] at eq
  rw [Finset.sum_eq_zero (s := Finset.filter (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 m)
    (Finset.antidiagonal m)),sub_zero] at eq
  · constructor
    · by_contra! h
      have z : s m = 0 := by
        simp [s,Finset.powersetCard_eq_empty.mpr (by simpa using h :
          (Finset.univ : Finset ι).card < m)]
      exact ne (by rw [eq,z,mul_zero])
    · rw [eq,mul_right_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
      exact (isIntegral_one.neg.pow _).mul (IsIntegral.sum _ fun _ _ =>
        IsIntegral.prod _ fun i _ => int i)
  · rintro ⟨i,j⟩ h
    rw [Finset.mem_filter,Finset.mem_antidiagonal,Set.mem_Ioo] at h
    change i + j = m ∧ 0 < i ∧ i < m at h
    rw [low j (by omega) (by omega),mul_zero]

variable [IsAlgClosed K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : End K V)

theorem first_trace (int : ∀ n : ℕ, 0 < n → IsIntegral ℤ (LinearMap.trace K V (T ^ n)))
    {m : ℕ} (pos : 0 < m) (low : ∀ n, 0 < n → n < m → LinearMap.trace K V (T ^ n) = 0)
    (ne : LinearMap.trace K V (T ^ m) ≠ 0) :
    m ≤ finrank K V ∧ IsIntegral ℤ (LinearMap.trace K V (T ^ m) / (m : K)) := by
  have hfin : {μ | T.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep T.independent_maxGenEigenspace
  let s := hfin.toFinset
  let J := (μ : s) × Fin (finrank K (T.maxGenEigenspace μ.val))
  let f : J → K := fun i => i.1.val
  have hi (i : J) : IsIntegral ℤ (f i) := by
    have h : T.HasUnifEigenvalue (f i) ⊤ := hfin.mem_toFinset.mp i.1.property
    exact isIntegral_eigenvalue_of_integral_traces T int (h.lt zero_lt_one)
  have tr (n : ℕ) : LinearMap.trace K V (T ^ n) = ∑ i, f i ^ n := by
    rw [trace_pow_eq_sum_maxGenEigenspace,Fintype.sum_sigma]
    simp [f,s]
    exact (Finset.sum_attach s (fun μ => (finrank K (T.maxGenEigenspace μ) : K) * μ ^ n)).symm
  have card : finrank K V = Fintype.card J := by
    apply Nat.cast_injective (R := K)
    simpa only [pow_zero,LinearMap.trace_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one] using tr 0
  rw [card,tr]
  exact first_sum f hi pos (fun n hn h => (tr n).symm.trans (low n hn h))
    (fun e => ne ((tr m).trans e))

end CatLib.Frobenius
