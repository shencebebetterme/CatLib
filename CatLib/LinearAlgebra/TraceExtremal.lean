/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:34:04 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceFourier

/-! # Minimal support and extremal bi-partial isometries

Equality in the support principle for an endpoint contraction is
equivalent to bidirectional saturation on partial-isometry multiples.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A]

def MultipleOfPartial (x : A) : Prop := ∃ (c : ℂ) (u : A), u * star u * u = u ∧ x = c • u

namespace TraceFourier
variable [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] [FiniteDimensional ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} (T : TraceFourier t u)

structure Extremal (x : A) : Prop where
  partial_source : MultipleOfPartial x
  partial_target : MultipleOfPartial (T.transform x)
  forward : T.target.schatten 0 (T.transform x) = T.source.schatten 1 x
  backward : T.source.schatten 0 x = T.target.schatten 1 (T.transform x)

theorem extremal_iff (h : T.Bound 1) {x : A} (nx : x ≠ 0) :
    T.Extremal x ↔ T.source.size x * T.target.size (T.transform x) = 1 := by
  have n : T.transform x ≠ 0 := fun e => nx (T.transform.injective (e.trans (map_zero _).symm))
  constructor
  · intro a
    have e := (T.source.support_partial_iff x).mpr a.partial_source
    have f := (T.target.support_partial_iff (T.transform x)).mpr a.partial_target
    apply mul_left_cancel₀ (T.source.schatten_pos 0 nx).ne'
    rw [← mul_assoc,← e,← a.forward,← f,← a.backward,mul_one]
  intro e
  obtain ⟨l,p⟩ := h.extremal one_pos nx (by simpa using e)
  have z : 1 ^ 2 * T.target.size (T.transform x) *
      T.source.size (T.transform.symm (T.transform x)) = 1 := by
    rw [one_pow,one_mul,LinearEquiv.symm_apply_apply,mul_comm,e]
  obtain ⟨r,q⟩ := (h.inverse zero_le_one).extremal one_pos n z
  change T.source.schatten 0 (T.transform.symm (T.transform x)) =
    1 * T.target.schatten 1 (T.transform x) at r
  rw [one_mul,LinearEquiv.symm_apply_apply] at r
  exact ⟨p,q,by simpa using l,r⟩

end TraceFourier

end CatLib
