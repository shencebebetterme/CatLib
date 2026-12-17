/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:02:54 +08:00
-/
module

public import CatLib.RepresentationTheory.Unitary
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Haar averaging and complete reducibility for compact group representations

Kirillov, Theorem 4.40. -/

@[expose] public section

namespace CatLib.RepresentationTheory

open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ComplexConjugate
variable {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ G V) (hρ : ∀ v, Continuous (fun g ↦ ρ g v))
    (μ : Measure G) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

/-- Integrate the translates of a Hermitian inner product against a full-support finite measure.
The integrand on a nonzero vector is positive near the identity. -/
@[instance_reducible] noncomputable def integralTranslatedInner : InnerProductSpace.Core ℂ V := by
  have hB (v w : V) : Continuous (fun g ↦ inner ℂ (ρ g v) (ρ g w)) := (hρ v).inner (hρ w)
  have hI (v w : V) : Integrable (fun g ↦ inner ℂ (ρ g v) (ρ g w)) μ :=
    (hB v w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact {
    inner := fun v w ↦ ∫ g, inner ℂ (ρ g v) (ρ g w) ∂μ
    conj_inner_symm := fun x y ↦ by rw [← integral_conj]; simp
    re_inner_nonneg := fun v ↦ by
      rw [← integral_re (hI v v)]
      exact integral_nonneg fun g ↦ inner_self_nonneg
    add_left := fun x y z ↦ by simp only [map_add, inner_add_left, integral_add (hI x z) (hI y z)]
    smul_left := fun x y r ↦ by simp [inner_smul_left, integral_const_mul]
    definite := by
      intro v hv
      by_contra hn
      have hcontinuous := Complex.continuous_re.comp (hB v v)
      have hp := integral_pos_of_integrable_nonneg_nonzero (μ := μ)
        (f := fun g ↦ (inner ℂ (ρ g v) (ρ g v)).re) hcontinuous
        (hcontinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun g ↦ inner_self_nonneg (𝕜 := ℂ) (x := ρ g v)) (x := 1)
        (show (inner ℂ (ρ 1 v) (ρ 1 v)).re ≠ 0 by simpa using (re_inner_self_pos (𝕜 := ℂ)).2 hn |>.ne')
      change 0 < ∫ g, RCLike.re (inner ℂ (ρ g v) (ρ g v)) ∂μ at hp
      rw [integral_re (hI v v), hv] at hp
      exact lt_irrefl _ hp }

/-- For a right-invariant measure, translating both arguments preserves the averaged form. -/
theorem integralTranslatedInner_invariant [IsMulRightInvariant μ] (a : G) (v w : V) :
    (integralTranslatedInner ρ hρ μ).inner (ρ a v) (ρ a w) =
      (integralTranslatedInner ρ hρ μ).inner v w := by
  change (∫ g, inner ℂ (ρ g (ρ a v)) (ρ g (ρ a w)) ∂μ) = _
  simp only [← Module.End.mul_apply, ← map_mul]
  exact integral_mul_right_eq_self (μ := μ) (fun g ↦ inner ℂ (ρ g v) (ρ g w)) a

private theorem semisimple_of_core {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ G W) (B : InnerProductSpace.Core ℂ W)
    (h : ∀ g v w, B.inner (σ g v) (σ g w) = B.inner v w) : σ.IsSemisimpleRepresentation := by
  let : NormedAddCommGroup W := B.toNormedAddCommGroup
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore B.toCore
  exact unitaryRepresentation_semisimple σ h

include hρ μ in
/-- A finite-dimensional continuous representation of a compact group with right Haar measure
is completely reducible. The orthogonal complements are formed for the averaged inner product. -/
theorem compactRepresentation_semisimple [FiniteDimensional ℂ V] [IsMulRightInvariant μ] :
    ρ.IsSemisimpleRepresentation :=
  semisimple_of_core ρ (integralTranslatedInner ρ hρ μ) (integralTranslatedInner_invariant ρ hρ μ)

end CatLib.RepresentationTheory
