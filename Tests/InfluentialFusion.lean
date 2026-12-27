/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:35:54 +08:00
-/
import papers.P2002_Etingof_Nikshych_Ostrik_OnFusionCategories.Main
import papers.P2006_Gelaki_Nikshych_NilpotentFusionCategories.Main
import papers.P2008_Etingof_Nikshych_Ostrik_WeaklyGroupTheoretical.Main
import papers.P2009_Etingof_Nikshych_Ostrik_FusionCategoriesAndHomotopy.Main
import papers.P1998_Tambara_Yamagami_SelfDualFusionRules.Main
import papers.P2008_Ostrik_FormalCodegrees.Main
import papers.P2011_Etingof_Gelaki_ReductionModuloPrimes.Main
import papers.P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology.Main
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main
import papers.P2019_Liu_Palcoux_Wu_FusionBialgebras.Main
import papers.P20210226_Etingof_Nikshych_Ostrik_UnitaryCategorification.Main
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Client checks for papers 27–38 -/

open CategoryTheory MonoidalCategory Limits CatLib CatLib.DavydovYetter
open scoped ComplexOrder Classical
noncomputable section
universe u

-- 27. Finiteness counts tensor equivalence classes including decomposable units.
example {I : Type} [Finite I] {R : Type*} [Ring R] (B : BasedRingData I R) :
    Finite (Quotient (Categorification.multifusionRealizationSetoid.{u,0} B ℂ)) :=
  Categorification.finite_multifusion_categorifications B ℂ

section Grading
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

-- 28. Every faithful grading is obtained by an onto map from U(C).
example [Fintype (SimpleClass C)] {G : Type*} [Group G]
    (d : FusionGrading k C G) (hd : d.IsFaithful) :
    ∃ f : fusionUniversalGradingGroup k C →* G, Function.Surjective f ∧
      ∀ i, f ((fusionUniversalGrading k C).degree i) = d.degree i :=
  ⟨d.lift _, d.lift_surjective _ hd, d.lift_degree _⟩

-- 29. For two-prime dimensions solvability is equivalent to weak group-theoreticity.
example [CharZero k] {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p ^ a * q ^ b : ℕ) : ℝ)) :
    IsSolvableFusion k C ↔ IsWeaklyGroupTheoreticalFusion k C :=
  ⟨weaklyGroupTheoretical_of_solvable k,
    fun h => h.solvable_of_two_prime_dimension hp hq dim⟩
end Grading

-- 30. The extension classification fixes the neutral embedding.
example (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (B : Type (u+1)) [Category.{u} B] [FusionCategory k B] :
    FusionGrading.MarkedModel.Classes k G B ≃ FusionGrading.MarkedBrauerPicardData.Classes k G B :=
  FusionGrading.markedBrauerPicardClassification k G B

-- Compare the algebraic parameters directly with pointed homotopy classes.
example (k G : Type u) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    (B : Type (u+1)) [Category.{u} B] [FusionCategory k B] :
    FusionGrading.MarkedBrauerPicardData.Classes k G B ≃
      PointedHomotopyClasses (nerveClassifyingSpace (ULift.{u+2} G)) (BrauerPicard.space k B) :=
  (FusionGrading.markedBrauerPicardClassification k G B).symm.trans
    (FusionGrading.pointedBrauerPicardClassification k B MulEquiv.ulift)

-- 31. Recovery of a linear tensor equivalence from the self-duality rules.
example {A : Type} [Fintype A] [DecidableEq A] [AddCommGroup A]
    {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    (e : TambaraYamagami.Label A ≃ SimpleClass C)
    (hmul : ∀ a b c, fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep =
      TambaraYamagami.fusion a b c) :
    ∃ (χ : A → A → ℂˣ) (τ : ℂ) (_ : TambaraYamagami.IsParameterPair χ τ)
      (E : C ≌ TambaraYamagami.Category χ τ), Nonempty E.functor.Monoidal ∧ E.functor.Linear ℂ :=
  TambaraYamagami.classification_of_split ℂ e hmul (split_of_isAlgClosed C ℂ)

-- 32. Arbitrary irreducible matrices over the categorical Grothendieck ring.
example {C V : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : GrothendieckRing C →+* Module.End ℂ V)
    (irr : InducedUnit.IsIrreducibleFusionRepresentation ρ) :
    IsDNumber (InducedUnit.representationCodegree ρ) :=
  InducedUnit.representationCodegree_isDNumber ρ irr

-- 33. No coefficient model supplied. The generic fiber recovers C and
-- specialization gives categories in almost all residue characteristics.
example (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category.{0} C] [FusionCategory k C] :
    {p : ℕ | p.Prime ∧ ¬ HasRecouplingReduction k C p}.Finite :=
  FusionCategory.finite_bad_recoupling_primes k C

example (C : Type*) [Category.{0} C] [FusionCategory ℂ C] :
    let P := FusionCategory.recouplingPresentation ℂ C
    Nonempty P.equiv.functor.Monoidal ∧ P.equiv.functor.Linear ℂ := by
  let P := FusionCategory.recouplingPresentation ℂ C
  exact ⟨⟨P.monoidal⟩, P.linear⟩

-- A single exceptional integer works simultaneously for all orderings.
example {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [Ring A]
    {B : BasedRingData I A} {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    (Q : Categorification B ℂ C) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ m →
      ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharP K p) (F : Q.rules.RigidForm K),
        Nonempty (FusionCategory K F.Space) ∧ ∀ {n : ℕ} (e : Fin n ≃ I),
          categoryTable ℂ (e.trans Q.indices) = categoryTable K (F.data.numbering e) := by
  obtain ⟨T,_,D,_,m,nz,h⟩ := Q.specialize_away_from
  refine ⟨m,nz,?_⟩
  intro p hp nd
  obtain ⟨L,field,_,ch,f,cat,eq⟩ := h p hp nd
  let K := AlgebraicClosure L
  exact ⟨K,inferInstance,inferInstance,inferInstance,D.map ((algebraMap L K).comp f),cat,eq⟩

section Cohomology
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D)
    [F.Monoidal] [F.Additive] [F.Linear k] (P Q : RelativeCenter F)

-- 34. Vanishing for nontrivial coefficients.
example [CharZero k] {n : ℕ} (pos : 0 < n) :
    IsZero ((Multilinear.complex k F P Q).homology n) :=
  Multilinear.ocneanu k F P Q pos

-- 35. The cohomology comparison itself needs no characteristic hypothesis.
example (n : ℕ) :
    withCoefficients k F P Q n ≃ₗ[k] (Multilinear.complex k F P Q).homology n :=
  Multilinear.cohomologyEquiv k F P Q n
end Cohomology

section Positivity
variable {I J A C : Type*} [Fintype I] [Fintype J] [Ring A] {B : BasedRingData I A} [Category* C]

-- 36. A single violated triple precludes a unitary ribbon categorification.
example [UnitaryRibbonFusionCategory C] {α β γ : A →+* ℂ}
    (bad : ¬ 0 ≤ B.schurSum α β γ) : ¬ Nonempty (Categorification B ℂ C) :=
  no_unitaryRibbon_categorification bad

-- 37. The weight is the squared dimension of an actual simple object.
example [BraidedFusionCategory ℂ C] (Q : Categorification B ℂ C)
    (pu : IsPseudoUnitary C) (χ : J → A →+* ℂ) :
    0 ≤ ∑ i, (fusionFPDim ℂ (Q.indices i).rep : ℂ) ^ 2 *
      ∏ j, χ j (B.basis i) / (fusionFPDim ℂ (Q.indices i).rep : ℂ) :=
  Q.normalized_character_moment_nonneg pu χ
end Positivity

-- 38. First-order associators modulo gauges over an arbitrary coefficient ring.
example (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C] :
    Quotient (AssociatorDeformation.gaugeSetoid (C := C) k) ≃ H3 C k :=
  AssociatorDeformation.classEquiv k

#print axioms FormalAssociator.rigidity
#print axioms tensor_formal_rigidity
#print axioms Categorification.finite_categorifications
#print axioms Categorification.finite_multifusion_categorifications
#print axioms finite_tensorFunctors_to_multifusion
#print axioms fusionUniversalGrading_faithful
#print axioms fusionUniversalGrading_neutral
#print axioms fusionUniversalGrading_lift
#print axioms PositiveBasis.Grading.lift_surjective
#print axioms IsWeaklyIntegralFusion.exists_squareClassGrading
#print axioms isIntegralFusion_of_odd_globalFPDim
#print axioms ClosedSimpleClasses.property_eq_units_of_trivial_grading
#print axioms LinearBraidedEquivalence.moritaOfCenters
#print axioms categoricallyMoritaEquivalent_iff_equivalentCenters
#print axioms solvable_of_primePower
#print axioms ClosedSimpleClasses.cyclicallyNilpotent_of_nilpotent_of_dvd
#print axioms IsWeaklyGroupTheoreticalFusion.solvable_of_two_prime_dimension
#print axioms FusionGrading.componentProduct
#print axioms FusionGrading.componentInversePair
#print axioms InvertibleBimoduleClass.IsMultiplicative.obstruction₃_eq_zero_iff_classes
#print axioms PicardMultiplication.AssociativeProducts.torsor
#print axioms InvertibleBimoduleClass.IsMultiplicative.extension_iff
#print axioms PicardMultiplication.AssociativeProducts.associatorTorsor
#print axioms FusionGrading.markedBrauerPicardClassification
#print axioms FusionGrading.extensionClassification
#print axioms FusionGrading.MarkedModel.extensionClassification_eq_iff
#print axioms FusionGrading.MarkedModel.existsUnique_classifyingClass
#print axioms crossedExtensionClassification
#print axioms BraidedCrossedExtension.crossedExtensionClassification_eq_iff
#print axioms BraidedCrossedExtension.isEquivalent_iff_common_class
#print axioms PicardModule.fundamentalGroup
#print axioms PicardModule.second
#print axioms PicardModule.third
#print axioms PicardModule.higher
#print axioms PicardModule.picard_equivalent_braidedAutGroupoid
#print axioms BraidedAutEquivClass.LiftClasses.exists_representing_iff
#print axioms FusionGrading.ChargedExtension.RealizesLift.equivalent_iff
#print axioms TambaraYamagami.add_comm_of_fusion
#print axioms TambaraYamagami.classification_of_split
#print axioms TambaraYamagami.equivalent_iff
#print axioms InducedUnit.representationCodegree_isDNumber
#print axioms InducedUnit.representationCodegree_conditions
#print axioms IntrinsicSphericalization.intrinsicDimension_isDNumber
#print axioms exists_normalized_pairing
#print axioms FusionMultiplicity.Rules.Recoupling.vacuum_of_rigid
#print axioms Categorification.recouplingPresentationLineIso
#print axioms Categorification.table_eq_of_rigidForm
#print axioms Categorification.specialize_away_from
#print axioms FusionCategory.recouplingPresentation
#print axioms FusionCategory.finite_bad_recoupling_primes
#print axioms HasRecouplingReduction.valuation_fiber
#print axioms IsGroupTheoreticalFusion.goodPrime_simple_dimension
#print axioms TambaraYamagami.goodPrime_iff
#print axioms RelativeCenter.rightRigidCategory
#print axioms exists_primitive
#print axioms Multilinear.ocneanu
#print axioms forgetSplitting
#print axioms injective_term
#print axioms Multilinear.comparisonIso
#print axioms Multilinear.cohomologyEquiv
#print axioms BasedRingData.dualSchur_iff
#print axioms Categorification.unitary_dualSchur
#print axioms no_unitaryRibbon_categorification
#print axioms Categorification.normalized_character_moment_nonneg
#print axioms TensorDeformation.classEquiv
#print axioms AssociatorDeformation.classEquiv
