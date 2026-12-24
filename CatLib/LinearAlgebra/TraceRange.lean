/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:49:34 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceOrthogonal

/-! # Ranges in subalgebras and projection tests for positive contractions -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} {x : A}

theorem IsStarSquare.smul (hx : IsStarSquare x) {r : ℂ} (hr : 0 ≤ r) :
    IsStarSquare (r • x) := by
  obtain ⟨u,rfl⟩ := hx
  have e : ((Real.sqrt r.re : ℂ) * Real.sqrt r.re) = r := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Complex.nonneg_iff.mp hr).1]
    exact Complex.ext rfl (Complex.nonneg_iff.mp hr).2
  refine ⟨(Real.sqrt r.re : ℂ) • u,?_⟩
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,
    smul_smul,e]

namespace IsPositiveTrace

theorem projection_iff_square (ht : IsPositiveTrace t)
    (hx : IsStarSquare x) (hc : IsStarSquare (1-x)) :
    IsStarProjection x ↔ (t (star x*x)).re = (t x).re := by
  refine ⟨fun hp => by rw [hx.star_eq,hp.isIdempotentElem.eq],fun h => ?_⟩
  have a := (Complex.nonneg_iff.mp (ht.positive_pair hc hx)).2
  rw [hx.star_eq] at h
  have z := (ht.orthogonal_iff hc hx).mp (Complex.ext (by
    rw [sub_mul,one_mul,map_sub,Complex.sub_re,Complex.zero_re,sub_eq_zero,h]) a.symm)
  rw [sub_mul,one_mul,sub_eq_zero] at z
  exact ⟨z.symm,hx.star_eq⟩

variable [FiniteDimensional ℂ A] (ht : IsPositiveTrace t)

theorem projection_iff_size (hc : IsStarSquare (1-x)) :
    IsStarProjection x ↔ ht.size x = (t x).re := by
  refine ⟨ht.size_projection,fun h => ?_⟩
  have hr := IsStarSquare.projection (ht.range_projection x)
  have a := (Complex.nonneg_iff.mp (ht.positive_pair hr hc)).2
  have z := (ht.orthogonal_iff hr hc).mp (Complex.ext (by
    rw [mul_sub,mul_one,ht.range_mul,map_sub,Complex.sub_re,Complex.zero_re,sub_eq_zero]
    exact h) a.symm)
  rw [mul_sub,mul_one,ht.range_mul,sub_eq_zero] at z
  exact z ▸ ht.range_projection x

theorem range_factor (x : A) : ∃ y, ht.rangeProj x = x*y := by
  let D := ht.expansion x
  refine ⟨∑ i, (D.coeff i)⁻¹ • (D.frame.source i * star (D.frame.vec i)),?_⟩
  change ∑ i, D.frame.target i = _
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : x * D.frame.source i = D.coeff i • D.frame.vec i := by
    exact (congrArg (· * D.frame.source i) D.combine.symm).trans (D.frame.combine_source _ _)
  rw [mul_smul_comm,← mul_assoc,e,smul_mul_assoc,inv_smul_smul₀ (D.coeff_ne i)]
  rfl

theorem range_mem (B : StarSubalgebra ℂ A) (hx : x ∈ B) : ht.rangeProj x ∈ B := by
  let u : B →ₗ[ℂ] ℂ := t.comp B.toSubalgebra.val.toLinearMap
  have hu : IsPositiveTrace u := ⟨fun a b => ht.1 a.val b.val,
    fun a => ht.2.1 a.val,fun a n => ht.2.2 a.val (fun e => n (Subtype.ext e))⟩
  let : FiniteDimensional ℂ B := FiniteDimensional.of_injective B.toSubalgebra.val.toLinearMap
    (fun _ _ e => Subtype.ext e)
  let y : B := ⟨x,hx⟩
  let p := hu.rangeProj y
  have hp : IsStarProjection p.val := ⟨congrArg Subtype.val (hu.range_projection y).isIdempotentElem.eq,
    congrArg Subtype.val (show star p = p from (hu.range_projection y).isSelfAdjoint)⟩
  suffices ht.rangeProj x = p.val by rw [this]; exact p.property
  apply ht.range_unique hp
  obtain ⟨z,hz⟩ := hu.range_factor y
  intro a
  have e : p.val = x*z.val := congrArg Subtype.val hz
  have f : p.val * x = x := congrArg Subtype.val (hu.range_mul y)
  exact ⟨fun h => by rw [e,← mul_assoc,h],fun h => by
    calc
      _ = a * (p.val * x) := by rw [f]
      _ = _ := by rw [← mul_assoc,h,f]⟩

end IsPositiveTrace
end CatLib
