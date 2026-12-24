/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:47:23 +08:00
-/
module

public import CatLib.LinearAlgebra.ProjectionTrace

/-! # Orthogonality of positive elements and range projections

For a faithful positive trace the trace pairing detects orthogonality on
positive inputs. An element's range projection can therefore be recovered
from its trace pairings with projections.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Ring A] [StarRing A]
    {x y : A}

/-- Algebraic positivity, without an ambient order. -/
def IsStarSquare (x : A) : Prop := ∃ u, x = star u * u

theorem IsStarSquare.projection (hx : IsStarProjection x) : IsStarSquare x :=
  ⟨x,by rw [show star x = _ from hx.isSelfAdjoint,hx.isIdempotentElem.eq]⟩

theorem IsStarSquare.star_eq (hx : IsStarSquare x) : star x = x := by
  obtain ⟨u,rfl⟩ := hx
  rw [star_mul,star_star]

namespace IsPositiveTrace
variable [Algebra ℂ A] [StarModule ℂ A] {t : A →ₗ[ℂ] ℂ}

theorem pair_squares (ht : IsPositiveTrace t) (x y : A) :
    t (star x*x*(star y*y)) = t (star (x*star y)*(x*star y)) := by
  rw [star_mul,star_star,← mul_assoc,ht.1 _ y]
  simp only [mul_assoc]

theorem positive_pair (ht : IsPositiveTrace t) (hx : IsStarSquare x) (hy : IsStarSquare y) :
    0 ≤ t (x*y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [ht.pair_squares]
  exact ht.square_nonneg _

theorem orthogonal_iff (ht : IsPositiveTrace t) (hx : IsStarSquare x) (hy : IsStarSquare y) :
    t (x*y) = 0 ↔ x*y = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [ht.pair_squares] at h
  have e := ht.zero_of_square_re (congrArg Complex.re h)
  rw [mul_assoc,← mul_assoc u,e,zero_mul,mul_zero]

variable [FiniteDimensional ℂ A] (ht : IsPositiveTrace t)

theorem annihilate_range (x y : A) : x * ht.rangeProj y = 0 ↔ x*y = 0 := by
  have h := ht.range_mul_iff y (1-x)
  simp only [sub_mul,one_mul,sub_eq_self] at h
  exact h.symm

theorem orthogonal_range (hx : IsStarSquare x) (hy : IsStarSquare y) :
    t (x * ht.rangeProj y) = 0 ↔ t (x*y) = 0 := by
  rw [ht.orthogonal_iff hx (.projection (ht.range_projection _)),
    ht.annihilate_range,ht.orthogonal_iff hx hy]

theorem range_ext (hx : IsStarSquare x) (hy : IsStarSquare y)
    (h : ∀ p, IsStarProjection p → (t (x*p) = 0 ↔ t (y*p) = 0)) :
    ht.rangeProj x = ht.rangeProj y := by
  have e (p : A) (hp : IsStarProjection p) :
      p * ht.rangeProj x = ht.rangeProj x ↔ p * ht.rangeProj y = ht.rangeProj y := by
    have k := h _ hp.one_sub
    rw [ht.1 x,ht.1 y,ht.orthogonal_iff (.projection hp.one_sub) hx,
      ht.orthogonal_iff (.projection hp.one_sub) hy,sub_mul,sub_mul,one_mul,one_mul,
      sub_eq_zero,sub_eq_zero,eq_comm (a := x),eq_comm (a := y)] at k
    rwa [← ht.range_mul_iff,← ht.range_mul_iff]
  have a := (e _ (ht.range_projection x)).mp (ht.range_projection x).isIdempotentElem
  have b := (e _ (ht.range_projection y)).mpr (ht.range_projection y).isIdempotentElem
  apply ht.projection_eq_of_re (ht.range_projection x) (ht.range_projection y) b
  exact ht.projection_re_mono (ht.range_projection y) (ht.range_projection x) a

end IsPositiveTrace
end CatLib
