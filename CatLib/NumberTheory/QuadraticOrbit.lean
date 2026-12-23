/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:50:10 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers
public import Mathlib.Data.Nat.Squarefree

/-! # Imaginary quadratic character values and primes in the formal codegree

An orbit of two distinct conjugate rows gives negative discriminants with
a common squarefree part. If their sum is not divisible by four, this part
is three modulo four.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticOrbit
open Finset
open scoped ComplexConjugate

variable {ι : Type*}

theorem common (s : Finset ι) (a : ι → ℕ)
    (modulus : ∀ i, a i % 4 = 0 ∨ a i % 4 = 3)
    (product : ∀ i j, IsSquare (a i * a j))
    (ne : ¬ 4 ∣ ∑ i ∈ s, a i) :
    ∃ d : ℕ, Squarefree d ∧ d % 4 = 3 ∧ d ∣ ∑ i ∈ s, a i := by
  have ex : ∃ i, a i % 4 = 3 := by
    by_contra! h
    exact ne (dvd_sum fun i _ => Nat.dvd_of_mod_eq_zero ((modulus i).resolve_right (h i)))
  obtain ⟨i,hi⟩ := ex
  obtain ⟨b,d,e,sd⟩ := exists_sq_mul_squarefree (a i)
  have nz : b ≠ 0 := by intro z; simp [← e,z] at hi
  have odd : Odd b := by
    rcases Nat.even_or_odd b with ⟨q,h⟩|h
    · have : 4 ∣ a i := ⟨q^2*d,by rw [← e,h]; ring⟩
      omega
    exact h
  have one : b ^ 2 % 4 = 1 := by exact_mod_cast Int.sq_emod_four_eq_one_of_odd (x:=(b:ℤ)) (by exact_mod_cast odd)
  rw [← e,Nat.mul_mod,one,one_mul,Nat.mod_mod] at hi
  refine ⟨d,sd,hi,dvd_sum fun j _ => sd.dvd_of_isSquare_mul ?_⟩
  obtain ⟨m,hm⟩ := (isSquare_iff_exists_sq _).mp (product i j)
  rw [← e,mul_assoc] at hm
  have dv : b ∣ m := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,hm.symm⟩
  obtain ⟨r,rfl⟩ := dv
  rw [mul_pow] at hm
  exact (isSquare_iff_exists_sq _).mpr ⟨r,mul_left_cancel₀ (pow_ne_zero 2 nz) hm⟩

def gap (z : ℂ) := -(z - conj z)^2

theorem integral_gap (z : ℂ) (iz : IsIntegral ℤ z) (ic : IsIntegral ℤ (conj z))
    (pair : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (σ z = z ∧ σ (conj z) = conj z) ∨
      (σ z = conj z ∧ σ (conj z) = z)) :
    ∃ a : ℕ, (a : ℂ) = gap z ∧ (a % 4 = 0 ∨ a % 4 = 3) := by
  obtain ⟨t,ht⟩ := integer_of_fixed_complex (iz.add ic) (by
    intro σ
    rw [map_add]
    rcases pair σ with ⟨h,l⟩|⟨h,l⟩
    · rw [h,l]
    rw [h,l]; ring)
  obtain ⟨n,hn⟩ := integer_of_fixed_complex (iz.mul ic) (by
    intro σ
    rw [map_mul]
    rcases pair σ with ⟨h,l⟩|⟨h,l⟩
    · rw [h,l]
    rw [h,l]; ring)
  have e : ((4*n-t^2 : ℤ) : ℂ) = gap z := by push_cast; rw [ht,hn,gap]; ring
  have pos : 0 ≤ 4*n-t^2 := by
    have real := congrArg Complex.re e
    rw [Complex.intCast_re] at real
    have nonneg : 0 ≤ ((4*n-t^2 : ℤ) : ℝ) := by
      rw [real,gap,sq]
      simp only [Complex.neg_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
        Complex.conj_re,Complex.conj_im]
      nlinarith [sq_nonneg z.im]
    exact_mod_cast nonneg
  refine ⟨(4*n-t^2).toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg pos,e],?_⟩
  have := Int.sq_emod_four t
  omega

theorem discriminant (z : ι → ℂ) (int : ∀ i, IsIntegral ℤ (z i))
    (pair : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (∀ i, σ (z i) = z i ∧ σ (conj (z i)) = conj (z i)) ∨
      (∀ i, σ (z i) = conj (z i) ∧ σ (conj (z i)) = z i)) :
    ∃ a : ι → ℕ, (∀ i, (a i : ℂ) = gap (z i)) ∧ (∀ i, a i % 4 = 0 ∨ a i % 4 = 3) ∧
      ∀ i j, IsSquare (a i * a j) := by
  have ic (i : ι) : IsIntegral ℤ (conj (z i)) := (int i).map (starRingEnd ℂ).toIntAlgHom
  choose a e l using fun i => integral_gap (z i) (int i) (ic i)
    (fun σ => (pair σ).imp (· i) (· i))
  refine ⟨a,e,l,fun i j => ?_⟩
  obtain ⟨m,hm⟩ := integer_of_fixed_complex (((int i).sub (ic i)).mul ((int j).sub (ic j))) (by
    intro σ
    rw [map_mul,map_sub,map_sub]
    rcases pair σ with h|h
    · rw [(h i).1,(h i).2,(h j).1,(h j).2]
    rw [(h i).1,(h i).2,(h j).1,(h j).2]; ring)
  have eq : ((a i * a j : ℕ) : ℂ) = (m : ℂ)^2 := by
    rw [Nat.cast_mul,e,e,hm,gap,gap]
    ring
  have t : ((a i * a j : ℕ) : ℤ) = m^2 := by exact_mod_cast eq
  exact (isSquare_iff_exists_sq _).mpr ⟨m.natAbs,by simpa only [Int.natAbs_natCast,Int.natAbs_pow] using congrArg Int.natAbs t⟩

end CatLib.QuadraticOrbit
