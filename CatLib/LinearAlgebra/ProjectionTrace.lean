/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:32:56 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenOperator

/-! # Faithful trace and inclusion of ranges -/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) {p q : A}

theorem projection_re (ht : IsPositiveTrace t) (hp : IsStarProjection p) : 0 ≤ (t p).re := by
  have h := ht.square_re p
  rwa [show star p = _ from hp.isSelfAdjoint,hp.isIdempotentElem.eq] at h

theorem projection_re_mono (ht : IsPositiveTrace t) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (e : q * p = p) : (t p).re ≤ (t q).re := by
  have h := ht.re_pair_le q p
  rw [show star p = _ from hp.isSelfAdjoint,show star q = _ from hq.isSelfAdjoint,
    hp.isIdempotentElem.eq,hq.isIdempotentElem.eq,e] at h
  linarith

theorem projection_eq_of_re (ht : IsPositiveTrace t) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (e : q * p = p) (k : (t q).re ≤ (t p).re) : p = q := by
  symm
  apply ht.eq_of_re_pair
  rw [show star p = _ from hp.isSelfAdjoint,show star q = _ from hq.isSelfAdjoint,
    hp.isIdempotentElem.eq,hq.isIdempotentElem.eq,e]
  linarith

variable [FiniteDimensional ℂ A]

theorem size_le_projection {x : A} (hq : IsStarProjection q) (e : q*x = x) :
    ht.size x ≤ (t q).re :=
  ht.projection_re_mono (ht.range_projection x) hq ((ht.range_mul_iff _ _).mp e)

theorem range_eq_of_le {x : A} (hq : IsStarProjection q) (e : q*x = x)
    (k : (t q).re ≤ ht.size x) : ht.rangeProj x = q :=
  ht.projection_eq_of_re (ht.range_projection x) hq ((ht.range_mul_iff _ _).mp e) k

theorem size_le_one (x : A) : ht.size x ≤ (t 1).re :=
  ht.size_le_projection ⟨one_mul _,star_one _⟩ (one_mul x)

theorem schatten_one_projection (hp : IsStarProjection p) : ht.schatten 1 p = (t p).re := by
  rw [ht.schatten_projection hp (by simp) one_pos,Real.rpow_one]

theorem schatten_two_projection (hp : IsStarProjection p) :
    ht.schatten (1/2) p ^ 2 = (t p).re := by
  rw [ht.schatten_two,show star p = _ from hp.isSelfAdjoint,hp.isIdempotentElem.eq]

end CatLib.IsPositiveTrace
