module

public import CatLib.FusionCategory.Frobenius

/-! # Frobenius divisibility for fusion categories and their module categories

Reader for [Sébastien Palcoux, Hexagon 2612.01644v1](https://hexagonmath.org/pdf/2612.01644v1).
The general assertion is a proposition. The reductions below state their
remaining inputs explicitly. See `papers/FrobeniusDivisibility/README.md`
for the dependency audit.
-/

public section
namespace CatLib.Frobenius.Palcoux

open CategoryTheory FusionCenter

/-! ## Theorem 1.1 and the reduction in §1.2 -/

/-- Equation (1.1) in the standard universes. The reduction to these
universes is `divisibility_of_standard`. -/
def Theorem11 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C

/-- The exact logical strength of the missing power estimates.
The reverse implication uses central induction and tensor powers.
The forward implication uses joint faithfulness and a monic annihilator. -/
theorem theorem11_iff_central_bounds : Theorem11 ↔ AllCentralBounds := by
  constructor
  · intro h C _ _ _ p hs
    exact (centralBounds_iff p).mpr ((divisibility_iff_spherical p hs).mp (h C))
  · intro h C _ _
    exact divisibility_of_central_bounds h C

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X)

/-- The conditional conclusion in the original universes of the category. -/
theorem theorem11_of_central_bounds (h : AllCentralBounds) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_central_bounds h C s X u

/-- The braided case does not require a pivotal structure or a local estimate. -/
theorem theorem11_braided [BraidedCategory C] :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_braided C s X u

/-- The pointed case applies also to noncommutative groups of invertible objects. -/
theorem theorem11_pointed (pt : IsPointedTensorCategory (C := C)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_pointed pt s X u

#check Divisibility.root
#check Divisibility.pivotal
#check Divisibility.fpDim
#check divisibility_iff_spherical
#check integral_four_mul_of_cover
#check isIntegral_of_integral_natCast_mul_pow
#check divisibility_of_spherical

/-! ## §§2–4. Coinvariants, braid characters and spectra

The homological localization and the four-point period argument are open.
-/

#check BraidCoinvariants.existsUnique_iff
#check BraidCoinvariants.π_append
#check BraidCoinvariants.append_append_braiding
#check BraidCoinvariants.epi_mul
#check BraidCoinvariants.mul_assoc
#check BraidCoinvariants.braiding_mul
#check Hochschild.boundaryOne_comp_boundaryTwo
#check isIntegral_eigenvalue_of_integral_traces
#check monochromaticBraidSpectrum_iff_characters
#check braid_eigenvalue_isUnit
#check braid_closure_isIntegral

/-! ## §§5–8. Norm estimates and the inverse trace tensor

`hasContractiveDiagonal_of_expansion` lists the needed estimates, the
closing identity and the action on test columns. The direct extraction
uses only the word norm. The power argument also works from local matrices.
-/

#check exists_absoluteValue_of_finitePlace
#check exists_pow_between_of_finitePlace
#check abv_det_le_prod
#check weighted_detValue_le
#check exists_better_refinement
#check exists_small_defect
#check contraction_loss_le
#check contraction_gain_nonpos
#check WordNormBounds.HasScalarLifts
#check WordNormBounds.partialTrace_pow_le
#check WordNormBounds.trace_le_one_of_expansion
#check actionPartialTrace_represented
#check hasContractiveDiagonal_of_expansion
#check traceDual_traceDualBasis
#check deligneDiagonal_eq_sum
#check deligneTrace_iff
#check diagonal_action
#check diagonal_sq
#check deligneDiagonal_even_pow
#check ratio_le_diagonal
#check boundedDiagonal_of_local_matrices
#check isIntegral_of_bounded_diagonal
#check divisibility_of_local_traces

/-! ## Proposition 9.1 and Theorem 1.2

The general grading reduction assumes Theorem 1.1. For braided categories
the graded result follows unconditionally. The module result additionally
takes a linking presentation and a realization of the graded corner.
-/

#check graded_divisibility_sqrt
#check graded_divisibility_fpDim
#check graded_divisibility_sqrt_of_braided
#check graded_divisibility_fpDim_of_braided
#check ModuleLink.squaredNorm_traces
#check ModuleLink.squaredNorm_positive_integral
#check ModuleLink.hasGradedCorner_of_product
#check ModuleLink.module_divisibility

end CatLib.Frobenius.Palcoux
