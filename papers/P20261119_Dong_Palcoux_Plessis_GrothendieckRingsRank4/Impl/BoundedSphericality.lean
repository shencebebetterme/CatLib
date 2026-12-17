/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SignedCorrectness
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.BoundedNormCorrectness
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CensusEntry
public import CatLib.Classification.RankFour.DualPairSpherical
public import CatLib.Classification.RankFour.FixedQuadraticDescent
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SurvivorField
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryMembership
public import CatLib.Classification.RankFour.QuarticSectorBound
public import CatLib.Classification.RankFour.CasimirMomentBridge
public import CatLib.Classification.RankFour.CasimirObstruction
public import CatLib.Classification.RankFour.Moments

/-! # Spherical descent after the finite reduction

The signed tensor used here is the one constructed from a complex fusion
category's spherical cover. Proposition 12.2 and the squared moments give
the contradiction in Theorem 12.3.
-/

@[expose] public section

namespace Papers.Rank4

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

def Coefficients.realQuartic (q : Coefficients) : Quartic :=
  ⟨q.cubic,q.quadratic,q.linear,q.constant⟩

theorem norm_survivor_moment {p n : Parameters} (hn : n ∈ ordinaryFieldCandidates)
    (ha : Associative p.tensor) (hd : (signedDomains n).Admits p) (hs : p.absolute ≠ n)
    (hnorm : jointNormTest (coefficients n.casimir) (coefficients p.casimir) = true) :
    7/8 < (coefficients n.casimir).realQuartic.reciprocalMoment +
      (coefficients p.casimir).realQuartic.reciprocalMoment := by
  obtain ⟨rfl,h | h⟩ := norm_candidates hn ha hd hs hnorm <;>
    rw [finalOrdinary_coefficients,h] <;>
    norm_num [Coefficients.realQuartic, firstSigned, secondSigned, Quartic.reciprocalMoment]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
theorem actual_signed_domains (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) :
    (signedDomains (Parameters.read (ordinaryTensor e))).Admits
      (Parameters.read (signedTensor sd e)) := by
  have entry (i j k : Fin 4) := mem_signedEntries.mpr (signedTensor_entry sd e i j k)
  exact ⟨entry 1 1 1,entry 1 1 2,entry 1 1 3,entry 1 2 2,entry 1 2 3,
    entry 1 3 3,entry 2 2 2,entry 2 2 3,entry 2 3 3,entry 3 3 3⟩

/-- Theorem 12.3 after the ordinary field test, the codegree norm condition,
and the squared-moment identities for the quartic candidate. The hypotheses
name the categorical inputs to the finite contradiction. -/
theorem spherical_of_census_and_squared_moments
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (hn : Parameters.read (ordinaryTensor e) ∈ ordinaryFieldCandidates)
    (hnorm : jointNormTest (coefficients (Parameters.read (ordinaryTensor e)).casimir)
      (coefficients (Parameters.read (signedTensor sd e)).casimir) = true)
    {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, -1 ≤ x i)
    (mass : ∑ i, w i = 4) (first : ∑ i, w i*x i = 1)
    (second : ∑ i, w i*(2*x i^2-1) = 1)
    (third : ∑ i, w i*(4*x i^3-3*x i) = 1)
    (atom : 2*((coefficients (Parameters.read (ordinaryTensor e)).casimir).realQuartic.reciprocalMoment +
      (coefficients (Parameters.read (signedTensor sd e)).casimir).realQuartic.reciprocalMoment) ≤
      ∑ i, if x i = 1 then w i else 0) :
    AdmitsSphericalStructure C := by
  by_contra h
  have strict := mt (spherical_of_absolute_parameters sd e hu) h
  have ha : Associative (Parameters.read (signedTensor sd e)).tensor := by
    rw [read_signedTensor sd e hu]
    exact signedTensor_associative sd e
  have hlt := norm_survivor_moment hn ha (actual_signed_domains sd e) strict hnorm
  exact (not_lt_of_ge (squared_moments_bound w x _ _ hw hx mass first second third atom)) hlt

namespace Coefficients

/-- The reciprocal-square power sum, evaluated over the rationals. -/
def rationalMoment (q : Coefficients) : ℚ :=
  ((q.linear : ℚ)/q.constant)^2-2*q.quadratic/q.constant

theorem rationalMoment_real (q : Coefficients) :
    (q.rationalMoment : ℝ) = q.realQuartic.reciprocalMoment := by
  simp [rationalMoment,realQuartic,Quartic.reciprocalMoment]

theorem rationalMoment_complex (p : Parameters) :
    ((coefficients p.casimir).rationalMoment : ℂ) =
      reciprocalSquareMoment (tensorCasimirPolynomial p.tensor) := by
  rw [tensorCasimirPolynomial_parameters,← coefficients_polynomial]
  generalize coefficients p.casimir = q
  have coeff {R : Type} [Ring R] (z : ℤ) (k : ℕ) (hk : k ≠ 0) :
      ((z : Polynomial R).coeff k) = 0 := by
    rw [← map_intCast (Polynomial.C : R →+* Polynomial R) z,Polynomial.coeff_C]
    simp [hk]
  simp [rationalMoment,reciprocalSquareMoment,Coefficients.polynomial,Polynomial.coeff_X_pow,
    Polynomial.coeff_X,coeff]

end Coefficients

open CatLib.FusionCenter
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

/-- The unconditional squared-moment obstruction for a category whose ordinary
table is the survivor of Proposition 12.2. The weights and indicators are
constructed on its spherical cover. -/
theorem finalOrdinary_moment_bound (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (survives : Parameters.read (ordinaryTensor e) = finalOrdinary) :
    (coefficients (Parameters.read (ordinaryTensor e)).casimir).realQuartic.reciprocalMoment +
      (coefficients (Parameters.read (signedTensor sd e)).casimir).realQuartic.reciprocalMoment ≤ 7/8 := by
  classical
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  let n := Parameters.read (ordinaryTensor e)
  let p := Parameters.read (signedTensor sd e)
  let q := ((coefficients n.casimir).rationalMoment + (coefficients p.casimir).rationalMoment)/2
  obtain ⟨T,ht,mass⟩ := casimir_forced_sector sd e
  have hm : ∑ b ∈ T, centerWeight (coverPivotal sd) b = (q : ℂ) := by
    rw [mass]
    simp only [q,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,Coefficients.rationalMoment_complex,
      n,p,read_ordinaryTensor sd e hu,read_signedTensor sd e hu]
  have bound := quartic_sector_weight_le sd ((Fintype.card_congr e).symm.trans (Fintype.card_fin 4))
    (finalOrdinary_signedDimensionField sd e hu survives).2 T q ht hm
  simp only [q,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,Coefficients.rationalMoment_real] at bound
  change (coefficients n.casimir).realQuartic.reciprocalMoment +
    (coefficients p.casimir).realQuartic.reciprocalMoment ≤ 7/8
  linarith

/-- The actual category admits a spherical structure as soon as its ordinary
table reaches the 41 candidates and its codegrees pass the joint norm filter.
No measure or indicator identities are hypotheses of this theorem. -/
theorem spherical_of_census_and_norm (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (hn : Parameters.read (ordinaryTensor e) ∈ ordinaryFieldCandidates)
    (hnorm : jointNormTest (coefficients (Parameters.read (ordinaryTensor e)).casimir)
      (coefficients (Parameters.read (signedTensor sd e)).casimir) = true) : AdmitsSphericalStructure C := by
  by_contra nonspherical
  have strict := mt (spherical_of_absolute_parameters sd e hu) nonspherical
  have assoc : Associative (Parameters.read (signedTensor sd e)).tensor := by
    rw [read_signedTensor sd e hu]
    exact signedTensor_associative sd e
  have dom := actual_signed_domains sd e
  obtain ⟨ordinary,_⟩ := norm_candidates hn assoc dom strict hnorm
  exact (not_lt_of_ge (finalOrdinary_moment_bound sd e hu ordinary))
    (norm_survivor_moment hn assoc dom strict hnorm)

/-- Every actual self-dual categorification of any of the 41 ordinary
tables of Proposition 12.2 is spherical. -/
theorem spherical_of_census (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (hn : Parameters.read (ordinaryTensor e) ∈ ordinaryFieldCandidates) :
    AdmitsSphericalStructure C :=
  spherical_of_census_and_norm sd e hu hn (actual_jointNormTest sd e hu)

/-- Every complex fusion category of rank four and global FP dimension
strictly below 1,000 admits a spherical structure. -/
theorem spherical_of_globalFPDim_lt_1000 (rank : Fintype.card (SimpleClass C) = 4)
    (bound : fusionGlobalFPDim (C := C) ℂ < 1000) : AdmitsSphericalStructure C := by
  classical
  by_cases sd : SelfDualSimples C
  · obtain ⟨e,u,_⟩ := category_number_duality ℂ rank
    obtain ⟨f,hu,mem⟩ := exists_mem_ordinaryCensus sd e u bound
    by_contra nonspherical
    have strict := mt (spherical_of_absolute_parameters sd f hu) nonspherical
    have assoc : Associative (Parameters.read (signedTensor sd f)).tensor := by
      rw [read_signedTensor sd f hu]
      exact signedTensor_associative sd f
    have hq := mem_signedPolynomials_of_associative assoc (actual_signed_domains sd f) strict
    exact nonspherical (spherical_of_census sd f hu
      (bounded_candidate_mem mem hq (actual_strengthenedNormTest sd f hu)))
  · exact spherical_of_not_selfDualSimples rank sd

/-- Theorem 5.1. A complex rank-four fusion category with a nonunit
invertible simple admits a spherical structure, in every FP dimension. -/
theorem spherical_of_nonunit_invertible (rank : Fintype.card (SimpleClass C) = 4)
    (g : SimpleClass C) (nonunit : g ≠ fusionUnitClass ℂ) (inv : IsTensorInvertible g.rep) :
    AdmitsSphericalStructure C := by
  by_contra ns
  have sd : SelfDualSimples C := by
    by_contra fail
    exact ns (spherical_of_not_selfDualSimples rank fail)
  exact ns (spherical_of_globalFPDim_lt_1000 rank
    (nonspherical_invertible_dimension_bound sd rank g nonunit inv ns))

end Papers.Rank4
