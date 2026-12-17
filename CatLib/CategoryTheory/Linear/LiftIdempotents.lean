/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:34:04 +08:00
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Group.Idempotent

/-! # Lifting idempotents in a finite-dimensional algebra

No nilpotence assumption on the kernel is needed. Stabilize the images
of left and right multiplication, then use a generalized inverse of a
power of the given element.
-/

@[expose] public section
namespace CatLib
open Filter
variable (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]

include k in
theorem exists_regular_power (x : A) :
    ∃ (n : ℕ) (a : A), n ≠ 0 ∧ x ^ n * a * x ^ n = x ^ n ∧ x ^ n * x ^ n * a = x ^ n := by
  have left := (LinearMap.mulLeft k x).eventually_iInf_range_pow_eq
  have right := (LinearMap.mulRight k x).eventually_iInf_range_pow_eq
  obtain ⟨n,hl,hr,hn⟩ := (left.and (right.and (eventually_gt_atTop 0))).exists
  have l : x ^ n ∈ LinearMap.range (LinearMap.mulLeft k x ^ (n+n)) := by
    apply (iInf_le (fun m : ℕ => LinearMap.range (LinearMap.mulLeft k x ^ m)) (n+n) :
      (⨅ m : ℕ, LinearMap.range (LinearMap.mulLeft k x ^ m)) ≤ _)
    rw [hl, LinearMap.pow_mulLeft]
    exact ⟨1, mul_one _⟩
  have r : x ^ n ∈ LinearMap.range (LinearMap.mulRight k x ^ (n+n)) := by
    apply (iInf_le (fun m : ℕ => LinearMap.range (LinearMap.mulRight k x ^ m)) (n+n) :
      (⨅ m : ℕ, LinearMap.range (LinearMap.mulRight k x ^ m)) ≤ _)
    rw [hr, LinearMap.pow_mulRight]
    exact ⟨1, one_mul _⟩
  rw [LinearMap.pow_mulLeft, pow_add] at l
  rw [LinearMap.pow_mulRight, pow_add] at r
  obtain ⟨a,ha⟩ := l
  obtain ⟨b,hb⟩ := r
  change x ^ n * x ^ n * a = x ^ n at ha
  change b * (x ^ n * x ^ n) = x ^ n at hb
  refine ⟨n,a,hn.ne',?_,ha⟩
  calc
    _ = (b * (x ^ n * x ^ n)) * a * x ^ n := by rw [hb]
    _ = x ^ n := by rw [mul_assoc b _ a, ha, mul_assoc, hb]

include k in
/-- An idempotent in the image of a multiplicative map lifts to an
idempotent in the source. -/
theorem lift_idempotent {B : Type*} [Monoid B] (F : A →* B) (x : A)
    (h : IsIdempotentElem (F x)) : ∃ e : A, IsIdempotentElem e ∧ F e = F x := by
  obtain ⟨n,a,hn,r,s⟩ := exists_regular_power k x
  refine ⟨x ^ n * a, show x ^ n * a * (x ^ n * a) = x ^ n * a by rw [← mul_assoc,r],?_⟩
  have e := congrArg F s
  rw [map_mul, map_mul, map_pow, h.pow_eq hn, h.eq] at e
  rw [map_mul, map_pow, h.pow_eq hn, e]

end CatLib
