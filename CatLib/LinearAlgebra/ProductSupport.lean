/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:45:08 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenOperator
public import CatLib.LinearAlgebra.TraceExtremal

/-! # Equality for products of Hilbert–Schmidt contractions

For operator contractions, equality of the two Hilbert–Schmidt
bounds is equivalent to two partial isometries with matching
initial and final projections. The orientation is essential.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open scoped Classical
attribute [local irreducible] schatten
set_option maxHeartbeats 500000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]
    {x y : A}
local notation "R" => ht.rangeProj
local notation "p" => ht.schatten 0
local notation "s" => ht.schatten (1/2)

theorem partial_range (h : x*star x*x = x) : R x = x * star x := by
  apply ht.range_unique
  · exact ⟨by rw [IsIdempotentElem,← mul_assoc,h],by rw [IsSelfAdjoint,star_mul,star_star]⟩
  intro v
  constructor
  · intro k
    rw [← mul_assoc,k]
  intro k
  simpa only [mul_assoc v,h] using congrArg (· * x) k

theorem partial_initial (h : x*star x*x = x) : R (star x) = star x * x := by
  have e := congrArg star h
  rw [star_mul,star_mul,star_star,← mul_assoc] at e
  simpa only [star_star] using ht.partial_range (x := star x) (by rw [star_star]; exact e)

theorem partial_of_unit_norm (h : MultipleOfPartial x) (n : p x = 1) :
    x*star x*x = x := by
  obtain ⟨v,hv,e⟩ := ht.partial_of_constant ((ht.two_eq_iff_constant x).mp
    ((ht.schatten_partial_iff x).mpr h))
  rw [n,Complex.ofReal_one,one_smul] at e
  rwa [e]

theorem hilbert_stabilized (h : p x ≤ 1) (e : s (x*y) = s y) :
    star x * (x*y) = y := by
  have u := ht.schatten_left (star x) (x*y)
  rw [ht.schatten_star (by simp),e] at u
  have v := u.trans (mul_le_of_le_one_left (ht.schatten_nonneg _ _) h)
  have z : (t (star y * (star x * (x*y)))).re = s y ^ 2 := by
    rw [← mul_assoc,← star_mul,← ht.schatten_two,e]
  symm
  apply ht.eq_of_re_pair
  rw [z,← ht.schatten_two,← ht.schatten_two,two_mul]
  exact add_le_add le_rfl (pow_le_pow_left₀ (ht.schatten_nonneg _ _) v 2)

theorem contractions_match (hx : p x ≤ 1) (hy : p y ≤ 1)
    (a : s (x*y) = s x) (b : s (x*y) = s y) :
    star x*x = y*star y := by
  have l := ht.schatten_left (star x) x
  rw [ht.schatten_star (by simp)] at l
  have r := ht.schatten_right y (star y)
  rw [ht.schatten_star (by simp)] at r
  have m := l.trans (mul_le_of_le_one_left (ht.schatten_nonneg _ _) hx)
  have n := r.trans (mul_le_of_le_one_right (ht.schatten_nonneg _ _) hy)
  have e : (t (star (star x*x) * (y*star y))).re = s (x*y) ^ 2 := by
    rw [star_mul,star_star,← mul_assoc,ht.1,ht.schatten_two,star_mul]
    simp only [mul_assoc]
  apply ht.eq_of_re_pair
  rw [e,← ht.schatten_two,← ht.schatten_two,two_mul]
  exact add_le_add (pow_le_pow_left₀ (ht.schatten_nonneg _ _) (m.trans_eq a.symm) 2)
    (pow_le_pow_left₀ (ht.schatten_nonneg _ _) (n.trans_eq b.symm) 2)

theorem hilbert_equality_iff (hx : p x ≤ 1) (hy : p y ≤ 1) :
    s (x*y) = s x ∧ s (x*y) = s y ↔
      x*star x*x = x ∧ y*star y*y = y ∧ R (star x) = R y := by
  constructor
  · rintro ⟨a,b⟩
    have e := ht.contractions_match hx hy a b
    have v : y*star y*y = y := by rw [← e,mul_assoc,ht.hilbert_stabilized hx b]
    have u : x*star x*x = x := by
      have g := ht.hilbert_stabilized (x := star y) (y := star x)
        (by rwa [ht.schatten_star (by simp)]) (by
          rwa [← star_mul,ht.schatten_star (by norm_num),ht.schatten_star (by norm_num)])
      have k := congrArg star g
      simp only [star_mul,star_star] at k
      rw [mul_assoc,e,← mul_assoc,k]
    exact ⟨u,v,by rw [ht.partial_initial u,ht.partial_range v,e]⟩
  rintro ⟨a,b,e⟩
  rw [ht.partial_initial a,ht.partial_range b] at e
  have r : s (x*y) = s y := by
    apply (sq_eq_sq₀ (ht.schatten_nonneg _ _) (ht.schatten_nonneg _ _)).mp
    rw [ht.schatten_two,ht.schatten_two,star_mul,mul_assoc,← mul_assoc (star x),e,b]
  refine ⟨r.trans ?_,r⟩
  apply (sq_eq_sq₀ (ht.schatten_nonneg _ _) (ht.schatten_nonneg _ _)).mp
  rw [ht.schatten_two,ht.schatten_two,e,ht.1]

end CatLib.IsPositiveTrace
