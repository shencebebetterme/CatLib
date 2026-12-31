/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:31:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusInertia
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Division

/-! # Testing poles on the torus and on each coordinate divisor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

open MvPolynomial

variable {A B b : MvPolynomial J k} [Fintype J] [IsAlgClosed k]

theorem radical_test (rel : IsRelPrime A B)
    (zero : ∀ x : J → k, aeval x b ≠ 0 → aeval x B = 0 → aeval x A = 0) :
    ∃ m : ℕ, B ∣ b ^ m := by
  have rad : b * A ∈ (Ideal.span {B}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k),mem_vanishingIdeal_iff]
    intro x hx
    rw [map_mul]
    by_cases h : aeval x b = 0
    · rw [h,zero_mul]
    rw [zero x h (mem_zeroLocus_iff.mp hx B (Ideal.mem_span_singleton_self B)),mul_zero]
  obtain ⟨n,hn⟩ := rad
  rw [Ideal.mem_span_singleton,mul_pow] at hn
  exact ⟨n,rel.symm.pow_right.dvd_of_dvd_mul_right hn⟩

omit [Fintype J] [IsAlgClosed k] in
/-- After testing the open torus, any possible pole over the given open
is divisible by the equation of a coordinate hyperplane through the center. -/
theorem find_axis {I : Finset J} {x : J → k} (hb : aeval x b ≠ 0) (hB : aeval x B = 0)
    {q : ℕ} (d : B ∣ (b * ∏ i ∈ I, X i)^q) :
    ∃ i, x i = 0 ∧ (X i : MvPolynomial J k) ∣ B := by
  induction I using Finset.induction_on generalizing b with
  | empty =>
    rw [Finset.prod_empty,mul_one] at d
    have u := map_dvd (aeval x) d
    rw [hB,map_pow,zero_dvd_iff] at u
    exact (pow_ne_zero _ hb u).elim
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi] at d
    by_cases h : x i = 0
    · by_cases v : X i ∣ B
      · exact ⟨i,h,v⟩
      have g : IsRelPrime B (X i) :=
        ((show Prime (X i : MvPolynomial J k) from X_prime).irreducible.isRelPrime_iff_not_dvd.mpr v).symm
      rw [mul_left_comm,mul_pow] at d
      exact ih hb (g.pow_right.dvd_of_dvd_mul_left d)
    rw [← mul_assoc] at d
    exact ih (b := b * X i) (by rw [map_mul,aeval_X]; exact mul_ne_zero hb h) d

theorem axis_test (rel : IsRelPrime A B)
    (zero : ∀ x : J → k, aeval x b ≠ 0 → aeval x B = 0 →
      ((∀ i, x i ≠ 0) ∨ ∃ i, x i = 0 ∧ X i ∣ B) → aeval x A = 0) :
    ∃ m : ℕ, B ∣ b^m := by
  obtain ⟨q,d⟩ := radical_test (b := b * ∏ i, X i) rel (by
    intro x hx h
    rw [map_mul,map_prod,ne_eq,mul_eq_zero,not_or] at hx
    exact zero x hx.1 h (.inl fun i => by
      simpa using (Finset.prod_ne_zero_iff.mp hx.2 i (Finset.mem_univ _))))
  exact radical_test rel fun x h e => zero x h e (.inr (find_axis h e d))

omit [IsAlgClosed k] [Fintype J] in
theorem rational_fraction {v : K} (m : v ∈ IntermediateField.adjoin k (range z)) :
    ∃ A B : MvPolynomial J k, B ≠ 0 ∧ IsRelPrime A B ∧
      aeval z B * v = aeval z A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp m
  by_cases h : b = 0
  · exact ⟨0,1,one_ne_zero,isRelPrime_one_right,by simp [h]⟩
  have ma : a ∈ poly (algebraMap k K) z := by rw [poly_eq]; exact ha
  have mb : b ∈ poly (algebraMap k K) z := by rw [poly_eq]; exact hb
  obtain ⟨P,rfl⟩ := ma
  obtain ⟨Q,rfl⟩ := mb
  obtain ⟨A,B,c,r,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' P Q
    (fun e => h (e ▸ map_zero _))
  change aeval z (c * B) ≠ 0 at h
  rw [map_mul,ne_eq,mul_eq_zero,not_or] at h
  refine ⟨A,B,fun e => h.2 (e ▸ map_zero _),r,?_⟩
  change _ * (aeval z (c*A) / aeval z (c*B)) = _
  rw [map_mul,map_mul,mul_div_mul_left _ _ h.1,mul_div_cancel₀ _ h.2]

theorem pole_test {v : K} (h : Parameters (algebraMap k K) z D b)
    (m : v ∈ IntermediateField.adjoin k (range z))
    (test : ∀ A B : MvPolynomial J k, B ≠ 0 → aeval z B * v = aeval z A →
      ∀ x : J → k, aeval x b ≠ 0 → aeval x B = 0 →
      ((∀ i, x i ≠ 0) ∨ ∃ i, x i = 0 ∧ X i ∣ B) → aeval x A = 0) :
    v ∈ D := by
  obtain ⟨A,B,n,r,e⟩ := rational_fraction m
  obtain ⟨q,c,eq⟩ := axis_test r (test A B n e)
  obtain ⟨u,eu,pr⟩ := h.unit
  have f : u.val ^ q * v = aeval z (c*A) := by
    change u.val = aeval z b at eu
    rw [eu,← map_pow,eq,map_mul,map_mul,← e]
    ring
  have t := D.mul_mem (D.pow_mem pr.inv q) (h.le (show aeval z (c*A) ∈ poly (algebraMap k K) z
    from ⟨_,rfl⟩))
  rwa [← f,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul] at t

end Axis

end CatLib.Frobenius.External.Companion.Specialization
