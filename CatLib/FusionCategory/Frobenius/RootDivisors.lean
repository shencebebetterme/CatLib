/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:00:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParameterDivisors
public import Mathlib.Algebra.MvPolynomial.Expand

/-! # The valuation at an axis after extracting roots of the parameters -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing MvPolynomial
variable {J k N : Type} [Field k] [Field N] [Algebra k N]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N}
variable {q : MvPolynomial J k} {G : Type} [Group G] {ρ : G →* RingAut N}

variable {m : ℕ} {i : J}

theorem expand_integral (h : 0 < m) :
    (expand m (σ := J) (R := k)).toRingHom.IsIntegral := by
  let f := (expand m (σ := J) (R := k)).toRingHom
  intro p
  change f.IsIntegralElem p
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← expand_C m c]
    exact f.isIntegralElem_map
  | add p r a b => exact a.add f b
  | mul_X p i a =>
    apply a.mul f
    let _ := f.toAlgebra
    apply IsIntegral.of_pow (R := MvPolynomial J k) (B := MvPolynomial J k) h
    rw [← expand_X]
    exact f.isIntegralElem_map

theorem comap_equal {A B : Type} [CommRing A] [CommRing B]
    {f : A →+* B} {I J : Ideal B} [I.IsPrime]
    (int : f.IsIntegral) (le : I ≤ J) (reverse : J.comap f ≤ I.comap f) : I = J := by
  refine le_antisymm le fun x hx => ?_
  by_contra e
  obtain ⟨P,m,t⟩ := int x
  exact (Ideal.comap_lt_comap_of_root_mem_sdiff (f := f) le
    (r := x) ⟨hx,e⟩ (Polynomial.map_monic_ne_zero m) (t.symm ▸ I.zero_mem)).not_ge reverse

theorem roots_independent (h : 0 < m) (ind : AlgebraicIndependent k (z^m)) :
    AlgebraicIndependent k z := by
  let g := (aeval z : MvPolynomial J k →ₐ[k] N).toRingHom
  change Injective g
  rw [RingHom.injective_iff_ker_eq_bot]
  symm
  apply comap_equal (expand_integral h) bot_le
  intro x hx
  have eq : aeval z (expand m x) = 0 := hx
  rw [aeval_expand] at eq
  rw [show x = 0 from ind (eq.trans (map_zero _).symm)]
  exact Ideal.zero_mem _

theorem Divisor.roots (d : Divisor (z^m) (X i : MvPolynomial J k) W)
    (p : 0 < m) : Divisor z (X i : MvPolynomial J k) W := by
  let g := (aeval z : MvPolynomial J k →ₐ[k] N).toRingHom
  have mem (x) : g x ∈ W := by
    induction x using MvPolynomial.induction_on with
    | C c =>
      change aeval z (C c) ∈ W
      simpa only [aeval_C] using d.mem (C c)
    | add x y a b => rw [map_add]; exact W.toSubring.add_mem a b
    | mul_X x j a =>
      rw [map_mul]
      apply W.toSubring.mul_mem a
      change aeval z (X j : MvPolynomial J k) ∈ W
      rw [aeval_X,← W.valuation_le_one_iff,← pow_le_one_iff_of_nonneg zero_le p.ne',
        ← map_pow,W.valuation_le_one_iff]
      simpa only [aeval_X,Pi.pow_apply] using d.mem (X j)
  let J' := RingHom.ker ((residue W).comp (g.codRestrict W.toSubring mem))
  let I := Ideal.span {(X i : MvPolynomial J k)}
  have : I.IsPrime := (Ideal.span_singleton_prime (X_ne_zero i)).mpr X_prime
  have iff (x) : x ∈ J' ↔ W.valuation (aeval z x) < 1 := by
    rw [RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff,W.valuation_lt_one_iff]; rfl
  have pull (x : MvPolynomial J k) : expand m x ∈ J' ↔ X i ∣ x := by
    rw [iff,aeval_expand,d.small]
  have eq : I = J' := by
    apply comap_equal (expand_integral p)
    · rw [Ideal.span_singleton_le_iff_mem]
      have t := (pull _).mpr (dvd_refl _)
      rw [expand_X] at t
      exact (show J'.IsPrime from RingHom.ker_isPrime _).mem_of_pow_mem _ t
    intro x hx
    obtain ⟨b,rfl⟩ := (pull x).mp hx
    rw [Ideal.mem_comap,Ideal.mem_span_singleton]
    change X i ∣ expand m (X i * b)
    rw [map_mul,expand_X]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ p.ne') _
  exact ⟨X_prime,mem,fun x => by rw [← iff,← eq]; exact Ideal.mem_span_singleton⟩

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
