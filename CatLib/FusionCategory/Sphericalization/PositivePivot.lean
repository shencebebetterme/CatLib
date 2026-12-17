/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:55:55 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.FusionCategory.Sphericalization.BalancedDimensions
public import CatLib.TensorCategory.Unitary.PseudoUnitary
public import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps

/-! # Intrinsic dimension bounds and the positive pivot (EGNO §§9.4–9.6)

The simple comparison is arbitrary. On the spherical cover the square of its
positive lift dimension computes the squared norm, independently of that choice.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory FusionCenter IntrinsicSphericalization
open scoped Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

section Dimensions

variable [Fintype (SimpleClass C)]

/-- EGNO 7.21.14. Each conjugate of a squared norm is a strictly positive
real, since it is the square of a real conjugate of a nonzero lift dimension. -/
theorem squaredNorm_conjugate_positive
    (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (i : SimpleClass C) :
    ∃ x : ℝ, 0 < x ∧ σ (squaredNormOfIso ℂ (e i)) = (x : ℂ) := by
  obtain ⟨a, ha, he⟩ := squaredNormOfIso_positive e i
  have nz : σ (squaredNormOfIso ℂ (e i)) ≠ 0 := by
    rw [he]
    exact (map_ne_zero σ).mpr (Complex.ofReal_ne_zero.mpr ha.ne')
  have val : σ (squaredNormOfIso ℂ (e i)) = ((σ (simpleDimension C i)).re : ℂ) ^ 2 := by
    rw [squaredNormOfIso_independent ℂ (e i) (BalancedCover.comparison.app i.rep),
      squaredNorm_of_balanced ℂ (BalancedCover.balanced_simple i.rep), map_pow,
      (conjugate_simpleDimension_perron σ i).1]
    rfl
  rw [← Complex.ofReal_pow] at val
  refine ⟨_, lt_of_le_of_ne (sq_nonneg _) ?_, val⟩
  intro h
  exact nz (by rw [val, ← h, Complex.ofReal_zero])

/-- EGNO 7.21.14. Removing the tensor unit leaves a sum of real squares
under every automorphism over the rationals. -/
theorem intrinsicDimension_sub_one_totallyNonnegative
    (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ x : ℝ, 0 ≤ x ∧ σ (categoricalDimOfIso ℂ e - 1) = (x : ℂ) := by
  let a (i : SimpleClass C) := (σ (simpleDimension C i)).re
  have real i : (a i : ℂ) = σ (simpleDimension C i) := (conjugate_simpleDimension_perron σ i).1
  refine ⟨(∑ i, a i ^ 2) - 1, sub_nonneg.mpr ?_, ?_⟩
  · simpa only [a, simpleDimension_unit, map_one, Complex.one_re, one_pow] using
      (Finset.single_le_sum (f := fun i => a i ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ (fusionUnitClass (C := C) ℂ)))
  · rw [map_sub, map_one, intrinsicDimension_eq_sum C e, map_sum, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_sum]
    simp only [map_pow, Complex.ofReal_pow, real]

/-- EGNO 9.4.1. For a simple label `i`, the real squared norm is bounded by
the square of its Frobenius–Perron dimension. -/
theorem squaredNorm_le_fpDim_sq (i : SimpleClass C) (e : i.rep ≅ (doubleDual C).obj i.rep) :
    (squaredNormOfIso ℂ e).re ≤ fusionFPDim ℂ i.rep ^ 2 := by
  obtain ⟨real, bound⟩ := conjugate_simpleDimension_perron (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) i
  change ((simpleDimension C i).re : ℂ) = simpleDimension C i at real
  change ‖simpleDimension C i‖ ≤ _ at bound
  rw [squaredNormOfIso_independent ℂ e (BalancedCover.comparison.app i.rep),
    squaredNorm_of_balanced ℂ (BalancedCover.balanced_simple i.rep)]
  change (simpleDimension C i ^ 2).re ≤ _
  rw [← real, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← real, Complex.norm_real, Real.norm_eq_abs] at bound
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bound 2

/-- EGNO 9.4.2. The dimension ratio is an algebraic integer in the real interval
`(0,1]`, for any choice of identifications of the simples with their double duals. -/
theorem intrinsicDimension_ratio (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    let z := categoricalDimOfIso ℂ e / (fusionGlobalFPDim (C := C) ℂ : ℂ)
    IsIntegral ℤ z ∧ (z.re : ℂ) = z ∧ 0 < z.re ∧ z.re ≤ 1 := by
  obtain ⟨real, pos, bound⟩ := conjugate_intrinsicDimension_bounds e (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)
  change ((categoricalDimOfIso ℂ e).re : ℂ) = categoricalDimOfIso ℂ e at real
  change 0 < (categoricalDimOfIso ℂ e).re at pos
  change (categoricalDimOfIso ℂ e).re ≤ fusionGlobalFPDim (C := C) ℂ at bound
  refine ⟨BalancedCover.dimension_quotient C e, ?_⟩
  rw [← real, ← Complex.ofReal_div, Complex.ofReal_re]
  exact ⟨rfl, div_pos pos (pos.trans_le bound), (div_le_one (pos.trans_le bound)).mpr bound⟩

end Dimensions

/-- Equality of pivotal dimensions on simple representatives determines a pivot. -/
theorem PivotalStructure.ext_of_simple_dimensions (p q : PivotalStructure C)
    (h : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = pivotalDimension ℂ q i.rep) :
    p = q := by
  have e : p.iso = q.iso := by
    apply Iso.ext
    apply Semisimple.additive_natTrans_ext (IsMultifusionCategory.semisimple (k := ℂ))
    intro i
    exact BalancedCover.lift_eq_of_trace_eq (X := i.rep) (p.iso.app i.rep) (q.iso.app i.rep) (h i)
  cases p
  cases q
  cases e
  rfl

/-- EGNO 9.5.1. A pseudo-unitary fusion category has a unique spherical pivot
with simple dimensions equal to the positive Frobenius–Perron dimensions. -/
theorem IsPseudoUnitary.existsUnique_positivePivot (h : IsPseudoUnitary C) :
    ∃! p : PivotalStructure C, p.IsSpherical ∧
      ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨p, hs, hp⟩ := positive_spherical_of_pseudoUnitary h
  have fp := p.dimension_eq_fpDim_of_positive hp
  exact ⟨p, ⟨hs, fp⟩, fun q hq ↦ q.ext_of_simple_dimensions p fun i ↦ (hq.2 i).trans (fp i).symm⟩

/-- EGNO 9.6.6. Weak integrality supplies the pseudo-unitarity hypothesis. -/
theorem IsWeaklyIntegralFusion.existsUnique_positivePivot (h : IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃! p : PivotalStructure C, p.IsSpherical ∧
      ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ) := by
  let := SimpleClass.fintype ℂ C
  exact (pseudoUnitary_of_weaklyIntegral h).existsUnique_positivePivot

end CatLib
