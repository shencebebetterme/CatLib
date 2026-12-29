/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairGalois
public import CatLib.Classification.RankFour.CubicGaloisPairing
public import CatLib.Classification.RankFour.QuadraticConductor
public import CatLib.Classification.RankFour.QuarticConductor

/-! # The rank-four dimension dichotomy from the two conductor estimates

The hypothesis records the quadratic and quartic instances of Lemma 3.6
used in §§3.4–3.5. The descent works directly on the category. It requires
neither a prior spherical structure nor a classification of its based ring.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open scoped IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The specializations of Lemma 3.6 needed in the strict branch of (3.1).
The quadratic estimate uses the fundamental discriminant of the field.
In degree four only the signed estimate is needed. -/
structure RankFourConductorBounds (C : Type*) [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] : Prop where
  quadratic (sd : SelfDualSimples C) (gap : StrictPerronBounds sd)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 2)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (S : QuadraticSpectrumData sd e) (m : ℕ) (large : 1 < m) (sf : Squarefree m)
    (mem : (Real.sqrt m : ℂ) ∈ signedDimensionField sd)
    (anti : S.τ (Real.sqrt m : ℂ) = -(Real.sqrt m : ℂ)) :
    QuadraticConductor.QuadraticConductorEstimates S (QuadraticConductor.fundamentalDiscriminant m)
  quartic (sd : SelfDualSimples C) (gap : StrictPerronBounds sd)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4) {v w : ℝ}
    (A : QuarticReciprocalOrbit (fusionGlobalFPDim (C := C) ℂ) (signedSquaredDimension sd)
      (signedDimensionField sd) v w) : Nonempty (QuarticSignedConductorEstimate A.q)

omit [Fintype (SimpleClass C)] in
private theorem selfDual_of_fixed_numbering (e : Fin 4 ≃ SimpleClass C)
    (fixed : ∀ j, fusionDualClass ℂ (e j) = e j) : SelfDualSimples C := by
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  let := simple_rightDual ℂ (e j).rep
  exact SimpleClass.of_eq_iff.mp ((SimpleClass.of_rep _).trans (fixed j).symm)

/-- In the cubic case a conjugate of the intrinsic dimension always
attains the Perron dimension. This case uses only §3.2. -/
theorem cubic_conjugate_dimension (rank : Fintype.card (SimpleClass C) = 4)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 3)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  classical
  obtain ⟨e, hu, fixed | pair⟩ := category_number_duality ℂ rank
  · have sd := selfDual_of_fixed_numbering e fixed
    by_contra none
    exact cubic_pairing_excludes_strict sd e hu ((strictPerronBounds_iff sd s).mpr none) degree
  · exact dualPair_conjugate_dimension e hu pair s

/-- Under the conductor estimates, the exceptional category and both
global dimensions are identified before the Table 1 census. -/
theorem dimension_dichotomy_of_conductors (rank : Fintype.card (SimpleClass C) = 4)
    (bounds : RankFourConductorBounds C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    AdmitsSphericalStructure C ∧
      ((∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ)) ∨
      (categoricalDimOfIso ℂ s = 5 ∧ Model.fibonacciSquared.Represents C ∧
        fusionGlobalFPDim (C := C) ℂ = (15 + 5 * Real.sqrt 5) / 2)) := by
  classical
  by_cases hit : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ)
  · obtain ⟨σ, he⟩ := hit
    exact ⟨IntrinsicSphericalization.spherical_of_conjugate_dimension s σ he, Or.inl ⟨σ, he⟩⟩
  obtain ⟨e, hu, fixed | pair⟩ := category_number_duality ℂ rank
  · have sd := selfDual_of_fixed_numbering e fixed
    have gap := (strictPerronBounds_iff sd s).mpr hit
    rcases (dimensionField_degrees_of_strict sd rank gap).1 with two | three | four
    · have common := signedDimensionField_eq_perron_of_strict sd rank gap
      have field (i : SimpleClass C) : (fusionFPDim ℂ i.rep : ℂ) ∈ signedDimensionField sd :=
        common ▸ fpDim_mem_perronField_of_strict sd rank gap i
      obtain ⟨dim, fp, model, spherical⟩ := QuadraticConductor.exceptional_of_quadratic_conductors
        sd rank gap common field two (bounds.quadratic sd gap two)
      exact ⟨spherical, Or.inr ⟨(signedSquaredDimension_eq sd s).symm.trans dim, model, fp⟩⟩
    · exact (cubic_pairing_excludes_strict sd e hu gap three).elim
    · obtain ⟨A⟩ := quartic_reciprocal_orbit_of_strict sd e hu four gap
      exact (quartic_orbit_excluded sd e hu four A (bounds.quartic sd gap four A).some).elim
  · exact (hit (dualPair_conjugate_dimension e hu pair s)).elim

/-- Theorem 3.1 from Lemma 3.6, with the scalar-conjugate category in the
pseudo-unitary alternative. -/
theorem galois_dichotomy_of_conductors (rank : Fintype.card (SimpleClass C) = 4)
    (bounds : RankFourConductorBounds C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    AdmitsSphericalStructure C ∧
      ((∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := C) σ.toRingEquiv; IsPseudoUnitary C) ∨
        (categoricalDimOfIso ℂ s = 5 ∧ Model.fibonacciSquared.Represents C ∧
          fusionGlobalFPDim (C := C) ℂ = (15 + 5 * Real.sqrt 5) / 2)) := by
  obtain ⟨sp, alt⟩ := dimension_dichotomy_of_conductors rank bounds s
  refine ⟨sp, alt.imp ?_ id⟩
  rintro ⟨σ, he⟩
  exact ⟨σ, pseudoUnitary_conjugate_of_dimension σ s he⟩

/-- The same alternative at the canonical simple double dual comparisons. -/
theorem sphericality_and_galois_dichotomy_of_conductors (rank : Fintype.card (SimpleClass C) = 4)
    (bounds : RankFourConductorBounds C) :
    let s := FusionCenter.simpleDoubleDualIso (C := C) ℂ
    AdmitsSphericalStructure C ∧
      ((∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := C) σ.toRingEquiv; IsPseudoUnitary C) ∨
        (categoricalDimOfIso ℂ s = 5 ∧ Model.fibonacciSquared.Represents C ∧
          fusionGlobalFPDim (C := C) ℂ = (15 + 5 * Real.sqrt 5) / 2)) := by
  exact galois_dichotomy_of_conductors rank bounds _

end CatLib.RankFour
