/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.LinearAlgebra.Lagrange

/-! # Intertwining via finite spectral interpolation
-/

@[expose] public section
noncomputable section
namespace Polynomial
open Polynomial Finset

/-- If the polynomials vanishing on finitely many values kill `x`, a polynomial in `x` with the
values `θ` conjugates `y` to `z` as soon as this holds between each two spectral parts. -/
theorem aeval_mul_of_spectral {K B : Type*} [Field K] [Ring B] [Algebra K B] {x y z : B}
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {v : ι → K} (hv : Set.InjOn v s)
    (hx : ∀ Q : K[X], (∀ j ∈ s, Q.eval (v j) = 0) → aeval x Q = 0) (P : K[X]) {a b d : K}
    (hd : d ≠ 0) (h₁ : a • (x * y) - b • (y * x) = d • z)
    (h₃ : a • (z * x) - b • (x * z) = d • y)
    (hc : ∀ i ∈ s, ∀ j ∈ s, ∀ c, a * v i - b * v j = d * c → (a * v j - b * v i) * c = d →
      P.eval (v j) * c = P.eval (v i)) :
    aeval x P * y = z * aeval x P := by
  classical
  set T := aeval x P
  let π : ι → B := fun j => aeval x (Lagrange.basis s v j)
  have hsum : ∑ j ∈ s, π j = 1 := by rw [← map_sum, Lagrange.sum_basis hv hs, map_one]
  have hbasis : ∀ {i j : ι}, i ∈ s → j ∈ s →
      (Lagrange.basis s v i).eval (v j) = if i = j then 1 else 0 := fun {i j} hi hj => by
    split_ifs with h
    · subst h; exact Lagrange.eval_basis_self hv hi
    · exact Lagrange.eval_basis_of_ne h hj
  have hP : ∀ (Q : K[X]) {i : ι}, i ∈ s →
      aeval x Q * π i = Q.eval (v i) • π i ∧ π i * aeval x Q = Q.eval (v i) • π i :=
    fun Q i hi => by
    have h := hx (Q * Lagrange.basis s v i - C (Q.eval (v i)) * Lagrange.basis s v i) fun j hj => by
      simp only [eval_sub, eval_mul, eval_C, hbasis hi hj]
      split_ifs with h <;> simp [h]
    rw [map_sub, sub_eq_zero, map_mul, map_mul, aeval_C, ← Algebra.smul_def] at h
    exact ⟨h, by rw [show π i * aeval x Q = aeval x Q * π i from
      by rw [← map_mul, ← map_mul, mul_comm], h]⟩
  have hX : ∀ {i : ι}, i ∈ s → x * π i = v i • π i ∧ π i * x = v i • π i := fun hi => by
    simpa using hP X hi
  suffices key : ∀ i ∈ s, ∀ j ∈ s, π i * (T * y) * π j = π i * (z * T) * π j by
    calc T * y = (∑ i ∈ s, π i) * (T * y) * ∑ j ∈ s, π j := by rw [hsum, one_mul, mul_one]
      _ = ∑ i ∈ s, ∑ j ∈ s, π i * (T * y) * π j := by rw [Finset.sum_mul, Finset.sum_mul_sum]
      _ = ∑ i ∈ s, ∑ j ∈ s, π i * (z * T) * π j :=
        sum_congr rfl fun i hi => sum_congr rfl (key i hi)
      _ = (∑ i ∈ s, π i) * (z * T) * ∑ j ∈ s, π j := by rw [Finset.sum_mul, Finset.sum_mul_sum]
      _ = z * T := by rw [hsum, one_mul, mul_one]
  intro i hi j hj
  have hb : ∀ w, π i * (x * w) * π j = v i • (π i * w * π j) ∧
      π i * (w * x) * π j = v j • (π i * w * π j) := fun w => by
    constructor
    · rw [← mul_assoc, (hX hi).2, smul_mul_assoc, smul_mul_assoc]
    · rw [mul_assoc, mul_assoc w, (hX hj).1, mul_smul_comm, mul_smul_comm, ← mul_assoc]
  have e₁ := congrArg (fun w => π i * w * π j) h₁
  have e₃ := congrArg (fun w => π i * w * π j) h₃
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, (hb y).1, (hb y).2, (hb z).1,
    (hb z).2, smul_smul, ← sub_smul] at e₁ e₃
  have hl : π i * (T * y) * π j = P.eval (v i) • (π i * y * π j) := by
    rw [← mul_assoc, (hP P hi).2, smul_mul_assoc, smul_mul_assoc]
  have hr' : π i * (z * T) * π j = P.eval (v j) • (π i * z * π j) := by
    rw [mul_assoc, mul_assoc z, (hP P hj).1, mul_smul_comm, mul_smul_comm, ← mul_assoc]
  rw [hl, hr']
  set c := d⁻¹ * (a * v i - b * v j)
  have hz : π i * z * π j = c • (π i * y * π j) := by
    rw [← smul_smul, e₁, inv_smul_smul₀ hd]
  rw [hz, smul_smul] at e₃ ⊢
  rcases eq_or_ne (π i * y * π j) 0 with h0 | h0
  · simp [h0]
  · congr 1
    exact (hc i hi j hj c (mul_inv_cancel_left₀ hd _).symm (smul_left_injective K h0 e₃)).symm

end Polynomial
