/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:03:54 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-! # Integral Fourier coefficients along a quadratic radical

If a family of algebraic integers and a family of conjugates of √m are
permuted simultaneously by Galois, their scalar product is an integer
multiple of m, for squarefree m. Applied to the three radicals of a
biquadratic field, this recovers the integral coordinates of four times
an algebraic integer without choosing an integral basis.
-/

@[expose] public section
namespace CatLib
open scoped Classical

theorem radical_fourier_integral {ι : Type*} [Fintype ι] (m : ℤ) (squarefree : Squarefree m)
    (r : ℂ) (rn : r≠0) (rs : r^2=(m:ℂ)) (a b : ι → ℂ)
    (ai : ∀ i, IsIntegral ℤ (a i)) (bi : ∀ i, b i=r ∨ b i= -r)
    (ρ : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm ι)
    (ma : ∀ σ i, σ (a i)=a (ρ σ i)) (mb : ∀ σ i, σ (b i)=b (ρ σ i)) :
    ∃ k : ℤ, (∑ i, if b i=r then a i else -a i) = (k:ℂ)*r := by
  classical
  let z := ∑ i, if b i=r then a i else -a i
  have zi : IsIntegral ℤ z := IsIntegral.sum _ fun i _ => by
    split <;> first | exact ai i | exact (ai i).neg
  have zr : z*r=∑ i,a i*b i := by
    rw [show z=∑ i, if b i=r then a i else -a i from rfl,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [h]
    · rw [(bi i).resolve_left h,neg_mul,mul_neg]
  have ri : IsIntegral ℤ r := (rs ▸ (isIntegral_intCast m) : IsIntegral ℤ (r^2)).of_pow (by decide : 0 < 2)
  have fix (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (z*r)=z*r := by
    rw [zr,map_sum]; simp only [map_mul,ma,mb]
    exact Equiv.sum_comp (ρ σ) (fun i => a i*b i)
  obtain ⟨n,hn⟩ := integer_of_fixed_complex (zi.mul ri) fix
  have sqfix (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (z^2)=z^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 rn)
    calc
      σ (z^2)*r^2 = σ (z^2*r^2) := by rw [rs,map_mul,map_intCast]
      _ = z^2*r^2 := by rw [← mul_pow,map_pow,fix]
  obtain ⟨j,hj⟩ := integer_of_fixed_complex (zi.pow 2) sqfix
  have nm : (n:ℂ)^2=(m:ℂ)*j := by rw [hn,mul_pow,rs,← hj,mul_comm]
  have div : m ∣ n^2 := ⟨j,by exact_mod_cast nm⟩
  obtain ⟨k,hk⟩ := (squarefree.dvd_pow_iff_dvd two_ne_zero).mp div
  refine ⟨k,mul_right_cancel₀ rn ?_⟩
  change z*r=(k:ℂ)*r*r
  rw [← hn,hk,Int.cast_mul,mul_assoc,← sq,rs,mul_comm]

end CatLib
