/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:20:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTrace
import all CatLib.FusionCategory.Frobenius.LocalTrace

/-! # One central object and finitely many places

For a fixed pivot, the simple dimensions generate a number field. Only
finite places at which some simple dimension is a nonunit need a test.
Induce the sum of one representative of each simple class to the center.
The underlying object has all simples as retracts, so a single diagonal
bound at each exceptional place controls all dimension ratios at once.

This reduces the local input for Theorem 1.1 of Hexagon 2612.01644v2.
The field and finite set may vary with the category and pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Limits FusionCenter NumberField
open scoped NNReal

attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (p : PivotalStructure C)

/-- One ambient number field containing the pivotal dimensions of all simples. -/
def pivotalDimensionField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range fun i : SimpleClass C => pivotalDimension ℂ p i.rep)

instance pivotalDimensionField_numberField : NumberField (pivotalDimensionField p) := by
  have h : FiniteDimensional ℚ (pivotalDimensionField p) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨i, rfl⟩
      exact (pivotalDimension_isIntegral ℂ p i.rep).tower_top)
  exact { to_finiteDimensional := h }

/-- The simple dimension viewed in the common number field. -/
def simpleDimension (i : SimpleClass C) : pivotalDimensionField p :=
  ⟨pivotalDimension ℂ p i.rep, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩

omit [Fintype (SimpleClass C)] in
theorem simpleDimension_ne_zero (i : SimpleClass C) : simpleDimension p i ≠ 0 := by
  intro h
  exact simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app i.rep) (congrArg Subtype.val h)

/-- Exactly the finite places where at least one denominator has value
different from one. -/
def exceptionalPlaces : Set (FinitePlace (pivotalDimensionField p)) :=
  ⋃ i : SimpleClass C, Function.mulSupport fun v => v (simpleDimension p i)

theorem exceptionalPlaces_finite : (exceptionalPlaces p).Finite :=
  Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (simpleDimension_ne_zero p i)

variable (C) in
/-- Central induction of a direct sum containing each simple once. -/
def centralGenerator : Center C :=
  centralInductionObj ℂ (⨁ fun i : SimpleClass C => i.rep)

/-- The biproduct inclusion and the counit section embed each simple. -/
theorem centralGenerator_summand (i : SimpleClass C) :
    ∃ (j : i.rep ⟶ (centralGenerator C).1) (q : (centralGenerator C).1 ⟶ i.rep),
      j ≫ q = 𝟙 i.rep := by
  unfold centralGenerator
  let F := fun i : SimpleClass C => i.rep
  exact ⟨biproduct.ι F i ≫ endCounitSection ℂ (⨁ F), endCounit ℂ (⨁ F) ≫ biproduct.π F i,
    by rw [Category.assoc, ← Category.assoc (endCounitSection ℂ _),
      endCounitSection_counit, Category.id_comp, biproduct.ι_π_self]⟩

variable (C) in
theorem centralGenerator_ne_zero : 𝟙 (centralGenerator C).1 ≠ 0 := by
  let i := fusionUnitClass (C := C) ℂ
  obtain ⟨j, q, hjq⟩ := centralGenerator_summand i
  intro h
  apply id_nonzero i.rep
  rw [← hjq, ← Category.id_comp q, h, zero_comp, comp_zero]

/-- The sum of squared simple dimensions in the dimension field. -/
def fieldSumSquares : pivotalDimensionField p := ∑ i, simpleDimension p i ^ 2

theorem coe_fieldSumSquares : (fieldSumSquares p : ℂ) = sumSquares p := by
  rw [fieldSumSquares, IntermediateField.coe_sum]
  simp only [IntermediateField.coe_pow, simpleDimension, sumSquares]

theorem fieldSumSquares_isIntegral : IsIntegral ℤ (fieldSumSquares p) := by
  apply (isIntegral_algebraMap_iff (B := ℂ)).mp
  change IsIntegral ℤ (fieldSumSquares p : ℂ)
  rw [coe_fieldSumSquares]
  exact IsIntegral.sum _ fun i _ => (pivotalDimension_isIntegral ℂ p i.rep).pow 2

/-- At all other finite places the numerator is integral and the
denominator is a unit. -/
theorem ratio_le_one_off_exceptional (v : FinitePlace (pivotalDimensionField p))
    (hv : v ∉ exceptionalPlaces p) (i : SimpleClass C) :
    v (fieldSumSquares p / simpleDimension p i) ≤ 1 := by
  have he : v (simpleDimension p i) = 1 := by
    by_contra h
    exact hv (Set.mem_iUnion.mpr ⟨i, Function.mem_mulSupport.mpr h⟩)
  rw [map_div₀, he, div_one]
  exact (isIntegral_iff_finitePlace_le_one _).mp (fieldSumSquares_isIntegral p) v

/-- For each of the finitely many exceptional places it suffices to find
one extension on which the diagonal of the same generator is contractive. -/
def ExceptionalTraceEstimates : Prop :=
  ∀ v ∈ exceptionalPlaces p, ∃ w : AbsoluteValue ℂ ℝ≥0,
    (∀ a : pivotalDimensionField p, (w (a : ℂ) : ℝ) = v a) ∧
      HasContractiveDiagonal p (centralGenerator C).1 (sumSquares p) w

/-- A uniform bound for extensions is sufficient since extensions exist. -/
theorem exceptionalTraceEstimates_of_extensions
    (h : ∀ v ∈ exceptionalPlaces p, ∀ (w : AbsoluteValue ℂ ℝ≥0),
      (∀ a : pivotalDimensionField p, (w (a : ℂ) : ℝ) = v a) →
        HasContractiveDiagonal p (centralGenerator C).1 (sumSquares p) w) :
    ExceptionalTraceEstimates p := by
  intro v hv
  obtain ⟨w, hw⟩ := exists_absoluteValue_of_finitePlace (pivotalDimensionField p) v
  exact ⟨w, hw, h v hv w hw⟩

/-- A single test at an exceptional place works for every simple class. -/
theorem ratio_le_one_of_exceptional_traces (h : ExceptionalTraceEstimates p)
    (v : FinitePlace (pivotalDimensionField p)) (i : SimpleClass C) :
    v (fieldSumSquares p / simpleDimension p i) ≤ 1 := by
  by_cases hv : v ∈ exceptionalPlaces p
  · obtain ⟨w, hw, hc⟩ := h v hv
    unfold HasContractiveDiagonal at hc
    obtain ⟨E, c, f, T, r, Word, s, scalar, hword, hn⟩ := hc
    obtain ⟨j, q, hjq⟩ := centralGenerator_summand i
    rw [← hw, IntermediateField.coe_div, coe_fieldSumSquares]
    exact_mod_cast ratio_le_one_of_diagonal ℂ T p s w scalar j q hjq (sumSquares p) hword hn
  · exact ratio_le_one_off_exceptional p v hv i

/-- Finite-place integrality in the common field yields the spherical
divisibility statement, including for simples outside the chosen list. -/
theorem sphericalDivisibility_of_ratio_le_one
    (h : ∀ (v : FinitePlace (pivotalDimensionField p)) (i : SimpleClass C),
      v (fieldSumSquares p / simpleDimension p i) ≤ 1) :
    SphericalDivisibility p := by
  intro X _
  let i := SimpleClass.of X
  have hi : IsIntegral ℤ (fieldSumSquares p / simpleDimension p i) :=
    (isIntegral_iff_finitePlace_le_one _).mpr fun v => h v i
  have he : (simpleDimension p i : ℂ) = pivotalDimension ℂ p X :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
      (pivotalDimension_iso p (SimpleClass.repOfIso X))
  have hz := (isIntegral_algebraMap_iff (B := ℂ)).mpr hi
  change IsIntegral ℤ ((fieldSumSquares p / simpleDimension p i : pivotalDimensionField p) : ℂ) at hz
  rw [IntermediateField.coe_div, coe_fieldSumSquares, he] at hz
  exact hz

/-- Testing the central generator at exceptional places suffices. -/
theorem sphericalDivisibility_of_exceptional_traces (h : ExceptionalTraceEstimates p) :
    SphericalDivisibility p :=
  sphericalDivisibility_of_ratio_le_one p (ratio_le_one_of_exceptional_traces p h)

/-- Recover power bounds for every central object. -/
theorem centralBounds_of_exceptional_traces (h : ExceptionalTraceEstimates p) :
    CentralBounds p :=
  (centralBounds_iff p).mpr (sphericalDivisibility_of_exceptional_traces p h)

/-- Theorem 1.1 in all universes from the finite tests in each spherical
category in the standard universes. -/
theorem divisibility_of_exceptional_traces
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
      (r : PivotalStructure E), r.IsSpherical → ExceptionalTraceEstimates r)
    (A : Type*) [Category* A] [FusionCategory ℂ A] : Divisibility A :=
  divisibility_of_spherical (fun E _ _ _ r hr =>
    sphericalDivisibility_of_exceptional_traces r (h E r hr)) A

end CatLib.Frobenius
