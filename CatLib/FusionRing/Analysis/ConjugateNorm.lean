/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:38:39 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Bishift

/-! # Trace norms and modular conjugation

The conjugation on the dual preserves all singular-value masses.
This includes the support assertion in Liu–Palcoux–Wu, Lemma 4.7.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A J : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

theorem conjugate_zero : P.conjugate 0 = 0 := by simp [conjugate]

theorem conjugate_injective : Function.Injective P.conjugate :=
  Function.Involutive.injective P.conjugate_conjugate

def conjugateFrame (F : PartialFrame J A) : PartialFrame J A where
  vec i := P.conjugate (F.vec i)
  nonzero i := fun e => F.nonzero _ (P.conjugate_injective (e.trans P.conjugate_zero.symm))
  partial_iso i := by
    rw [← P.conjugate_star,← P.conjugate_mul,← P.conjugate_mul,F.partial_iso]
  left := fun _ _ h => by rw [← P.conjugate_star,← P.conjugate_mul,F.left h,P.conjugate_zero]
  right := fun _ _ h => by rw [← P.conjugate_star,← P.conjugate_mul,F.right h,P.conjugate_zero]

theorem conjugate_mass (F : PartialFrame J A) :
    (P.conjugateFrame F).mass P.trace = F.mass P.trace := by
  ext i
  change (P.trace (star (P.conjugate (F.vec i)) * P.conjugate (F.vec i))).re = _
  rw [← P.conjugate_star,← P.conjugate_mul,P.trace_conjugate,Complex.star_def,Complex.conj_re]
  rfl

theorem conjugate_combine [Fintype J] (F : PartialFrame J A) (f : J → ℂ) :
    P.conjugate (F.combine f) = (P.conjugateFrame F).combine (star f) := by
  let g : A →+ A := ⟨⟨P.conjugate,P.conjugate_zero⟩,P.conjugate_add⟩
  change g (∑ i, f i • F.vec i) = _
  rw [map_sum,PartialFrame.combine_eq]
  exact sum_congr rfl fun i _ => P.conjugate_smul (f i) _

variable [FiniteDimensional ℂ A]

theorem conjugate_norm {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : A) :
    P.trace_positive.schatten a (P.conjugate x) = P.trace_positive.schatten a x := by
  let D := P.trace_positive.expansion x
  conv_lhs => rw [← D.combine,P.conjugate_combine,P.trace_positive.schatten_combine ha,
    P.conjugate_mass]
  exact WeightedLp.lp_congr fun _ => norm_star _

theorem conjugate_range (x : A) :
    P.trace_positive.rangeProj (P.conjugate x) = P.conjugate (P.trace_positive.rangeProj x) := by
  apply P.trace_positive.range_unique (P.projection_conjugate (P.trace_positive.range_projection _))
  intro u
  obtain ⟨v,rfl⟩ := (show Function.Involutive P.conjugate from P.conjugate_conjugate).surjective u
  rw [← P.conjugate_mul,← P.conjugate_mul,P.conjugate_injective.eq_iff,
    P.conjugate_injective.eq_iff,P.trace_positive.range_mul_iff]

theorem conjugate_size (x : A) :
    P.trace_positive.size (P.conjugate x) = P.trace_positive.size x := by
  rw [IsPositiveTrace.size,P.conjugate_range,P.trace_conjugate,Complex.star_def,Complex.conj_re]
  rfl

end CatLib.FusionBialgebra
