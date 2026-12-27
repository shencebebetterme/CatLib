/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:52:24 +08:00
-/
import papers.P1963_MacLane_NaturalAssociativity.Main
import papers.P2006_Kock_UnitsInMonoidalCategories.Main
import papers.P1993_Joyal_Street_BraidedTensorCategories.Main
import papers.P2004_Baez_Lauda_TwoGroups.Main
import papers.P1960_Watts_AdditiveFunctors.Main
import papers.P1990_Deligne_CategoriesTannakiennes.Main
import papers.P2003_Etingof_Ostrik_FiniteTensorCategories.Main
import papers.P2004_Etingof_Nikshych_Ostrik_RadfordFormula.Main
import papers.P1985_Radford_HopfAlgebrasWithProjection.Main
import papers.P1998_Barrett_Westbury_SphericalCategories.Main
import papers.P2019_Etingof_Ostrik_Semisimplification.Main
import papers.P20241206_Galindo_UnitaryFusionCategories.Main

/-! # Client checks for papers 39–50 -/

open CategoryTheory MonoidalCategory Limits CatLib
noncomputable section
universe u

-- 39. Every two parallel structural composites in the free monoidal category agree.
example {I : Type*} {x y : FreeMonoidalCategory I} (f g : x ⟶ y) : f = g :=
  Subsingleton.elim _ _

-- 40. Compare two multiplications without first choosing a unitor for either.
example {C : Type*} [Category* C] [MonoidalCategory C] {I J : C}
    (m : I ⊗ I ≅ I) (n : J ⊗ J ≅ J)
    [(tensorLeft I).Full] [(tensorLeft I).Faithful]
    [(tensorLeft J).Full] [(tensorLeft J).Faithful] :
    ∃ e : I ≅ J, m.hom ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ n.hom :=
  (existsUnique_unitIso m n).exists

-- 41. Both functors in strictification are braided by typeclass inference.
example (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    (Strictification.strictMonoidalEquivalence C).inverse.Braided := inferInstance

-- 42. The inverse to classification realizes every class of cohomology data.
example (a : CategoricalGroupTriple.Classes.{u}) :
    ∃ X, CategoricalGroup.classification X = a :=
  CategoricalGroup.classification.surjective a

-- 43. The bimodule coefficient is the actual image of the rank-one module.
example {R : Type u} [Ring R] {D : Type*} [Category.{u} D] [Abelian D]
    (F : ModuleCat.{u} R ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] :
    (ModuleEilenbergWatts.ofRightExact F).V = F.obj (ModuleCat.of R R) := rfl

-- 44. It suffices to have natural dimensions on the simple representatives.
example (C : Type*) [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    (h : ∀ i : SimpleClass C, ∃ d : ℕ, FusionCenter.symmetricDimension ℂ i.rep = d) :
    ∀ X : C, ∃ n : ℕ, 0 < n ∧ IsZero (exteriorPower ℂ X n) :=
  (isTannakian_iff_exists_isZero_exteriorPower C).mp
    ((isTannakian_iff_simple_symmetricDimension_nat C).mpr h)

section Finite
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FiniteTensorCategory k C]

-- 45. Apply a dominant quasi-tensor functor to a projective.
example {D : Type*} [Category* D] [FiniteTensorCategory k D] {F : C ⥤ D} [F.Additive]
    (q : QuasiTensorStructure k F) (h : IsDominant F) (P : C) [Projective P] :
    Projective (F.obj P) :=
  (q.preservesProjectives_of_dominant k h).projective_obj inferInstance

-- 46. Evaluate the comparison at any object, including nonprojectives.
example {D : C} (h : IsDistinguishedObject D) (X : C) :
    (doubleDual C).obj X ≅ ((Dᘁ : C) ⊗ (doubleLeftDual C).obj X) ⊗ D :=
  (Radford.isomorphism k h).app X
end Finite

-- 47. The splitting determines an actual bialgebra isomorphism.
example {k A K : Type*} [Field k] [Ring A] [Bialgebra k A] [Ring K] [HopfAlgebra k K]
    (i : K →ₐc[k] A) (π : A →ₐc[k] K) (s : ∀ h : K, π (i h) = h) :
    RadfordBiproduct.Bosonization i π s ≃ₐc[k] A :=
  RadfordBiproduct.bosonizationEquiv i π s

-- Both radicals vanish without semisimplicity or algebraic closure.
example (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
    [RigidCategory C] [p : PivotalStructure C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [h : IsAdditiveSpherical k C] :
    letI := p.trace_tensorStable k h.out
    letI := TensorStable.projectPivot (p.cyclicTrace k).relation p
    ∀ (X Y : (p.cyclicTrace k).Quot) (g : Y ⟶ X),
      (∀ f : X ⟶ Y, ChosenPivotal.rightTrace (f ≫ g) = 0) → g = 0 :=
  fun X Y => ((IsAdditiveSpherical.negligible_quotient k C).2 X Y).2

section Quotient
variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C]
  [TensorCategory k C] (p : PivotalStructure C) (hs : p.IsTraceSpherical)

-- 48. The projection is strong monoidal for the descended tensor.
example : letI := p.trace_tensorStable k hs
    (p.cyclicTrace k).project.Monoidal := by
  letI := p.trace_tensorStable k hs
  infer_instance

-- 49. A finite set of surviving classes suffices, even when the source is not fusion.
variable [IsAlgClosed k] [Small.{u} (p.cyclicTrace k).Label]

example (h : Finite (p.cyclicTrace k).Label) :
    letI := p.semisimplification k hs
    IsFusionCategory k (p.cyclicTrace k).Quot :=
  (p.semisimplification_fusion_iff k hs).mpr h

-- Choose both structures on the very same quotient and use its ordinary Hom.
example :
    letI := p.semisimplification k hs
    letI := p.sphericalQuotient k hs
    ∀ {X Y : (p.cyclicTrace k).Quot} (f : X ⟶ Y),
      (∀ g : Y ⟶ X, SphericalCategory.trace (f ≫ g) = 0) → f = 0 :=
  p.sphericalQuotient_nondegenerate k hs

example (i : (p.cyclicTrace k).Label) :
    ((p.cyclicTrace k).simpleEquiv i).rep ≅
      (p.cyclicTrace k).project.obj ((p.cyclicTrace k).rep i) :=
  (p.cyclicTrace k).simpleRepIso i
end Quotient

-- 50. Two unitary ribbons have equal twists everywhere.
example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [DaggerCategory C]
    {r s : RibbonStructure C} (hr : IsUnitaryRibbon r) (hs : IsUnitaryRibbon s) :
    r.θ = s.θ := by rw [hr.unique hs]

-- Galindo 3.2 and 3.5 start with an arbitrary braiding.
example {C : Type*} [Category* C] [UnitaryFusionCategory C] [BraidedCategory C] :
    ∃! r : RibbonStructure C, IsUnitaryRibbon r :=
  CatLib.Unitary.existsUnique_unitaryRibbon

-- A weakly integral unitary braided category has a canonical ribbon
-- whose standard solutions give its categorical trace.
example {C : Type*} [Category* C] [UnitaryBraidedFusionCategory C]
    (hw : IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ r : RibbonStructure C, FusionCenter.PositiveRibbon r ∧ r.HasStandardSolutions := by
  obtain ⟨r, h, _⟩ := existsUnique_unitaryRibbon_of_weaklyIntegral hw
  exact ⟨r, h.positive, h.standard_solutions⟩

#print axioms FreeMonoidalCategory.subsingleton_hom
#print axioms Strictification.strictMonoidalEquivalence
#print axioms Strictification.strictMonoidalEquivalence_isMonoidal
#print axioms existsUnique_unit_comparison
#print axioms existsUnique_unitIso
#print axioms existsUnique_tensorator_unit
#print axioms CategoryTheory.braiding_leftUnitor
#print axioms Strictification.evaluation_braiding
#print axioms Strictification.strictMonoidalEquivalence_braided
#print axioms Strictification.strictMonoidalEquivalence_inverse_braided
#print axioms AbelianThreeCocycle.braidedFunctor_iff
#print axioms PointedBraidedFusion.classification
#print axioms PointedBraidedFusion.classificationOnModels
#print axioms CategoricalGroup.classification
#print axioms CategoricalGroup.classification_classOf
#print axioms CategoricalGroup.equivalent_iff
#print axioms TensorPresentation.universal
#print axioms ModuleEilenbergWatts.existsUnique_desc
#print axioms ModuleEilenbergWatts.ofRightExact
#print axioms FiniteEilenbergWatts.finite_eilenbergWatts
#print axioms IsPositiveSymmetric.isTannakian
#print axioms isTannakian_iff_positive
#print axioms isZero_exteriorPower_iff_lt
#print axioms symmetricDimension_nat_iff_exists_isZero_exteriorPower
#print axioms isTannakian_iff_simple_symmetricDimension_nat
#print axioms isTannakian_iff_symmetricDimension_nat
#print axioms isTannakian_iff_exists_isZero_exteriorPower
#print axioms QuasiTensorStructure.preservesProjectives_of_dominant
#print axioms QuasiTensorStructure.regularObjectImage
#print axioms QuasiTensorStructure.dimensionRatio_nat
#print axioms QuasiTensorStructure.map_integralRegularObject
#print axioms Radford.isomorphism
#print axioms Radford.isomorphismMonoidal
#print axioms Radford.isomorphism_unit
#print axioms Radford.exists_power_monoidal
#print axioms RadfordBiproduct.braidedHopfAlgebra
#print axioms RadfordBiproduct.normalForm_mul
#print axioms RadfordBiproduct.normalForm_comul
#print axioms RadfordBiproduct.bosonizationEquiv
#print axioms RadfordBiproduct.bosonizationEquiv_pure
#print axioms RadfordBiproduct.bosonization_antipode
#print axioms TensorStable.quotientMonoidal
#print axioms TensorStable.projectMonoidal
#print axioms TensorStable.quotientRigid
#print axioms TensorStable.projectPivot_trace
#print axioms TensorStable.projectPivot_spherical
#print axioms PivotalStructure.trace_tensorStable
#print axioms IsAdditiveSpherical.negligible_quotient
#print axioms PivotalStructure.sphericalQuotient
#print axioms PivotalStructure.sphericalQuotient_nondegenerate
#print axioms CyclicTrace.mem_radical_iff_components
#print axioms CyclicTrace.mem_radical_iff
#print axioms negligible_iff_entries
#print axioms PivotalStructure.radical_tensor
#print axioms PivotalStructure.tensor_radical
#print axioms CyclicTrace.generators
#print axioms CyclicTrace.simpleEquiv
#print axioms CyclicTrace.simpleRepIso
#print axioms CyclicTrace.gradedEquivalence
#print axioms PivotalStructure.semisimplification
#print axioms PivotalStructure.semisimplification_semisimple
#print axioms PivotalStructure.semisimplification_fusion_iff
#print axioms CatLib.Unitary.automatic_braiding
#print axioms CatLib.Unitary.dual_square_bound
#print axioms CatLib.Unitary.dual_maps
#print axioms CatLib.Unitary.Closures
#print axioms CatLib.Unitary.summand_bound
#print axioms CatLib.Unitary.sum_le_closure
#print axioms CatLib.Unitary.tensor_cup_dagger
#print axioms CatLib.Unitary.Closures.tensor
#print axioms CatLib.Unitary.positive_closures
#print axioms CatLib.Unitary.decomposition_bound
#print axioms CatLib.Unitary.fpDim_le_standard
#print axioms CatLib.Unitary.squaredNorm_eq_fpDim_sq
#print axioms CatLib.Unitary.pseudoUnitary
#print axioms CatLib.Unitary.existsUnique_unitaryRibbon
#print axioms RibbonStructure.parameterize
#print axioms RibbonStructure.ribbonTorsor
#print axioms pseudoUnitary_iff_existsUnique_positiveRibbon
#print axioms IsUnitaryRibbon.unique
#print axioms IsUnitaryIso.of_scalar_torsion
#print axioms unitary_app_of_simple
#print axioms RibbonStructure.twist_unitary
#print axioms DualitySolution.closures_of_positive_dimension
#print axioms FusionCenter.PositiveRibbon.hasStandardSolutions
#print axioms isUnitaryRibbon_iff_positive
#print axioms pseudoUnitary_iff_existsUnique_unitaryRibbon
#print axioms existsUnique_unitaryRibbon_of_weaklyIntegral
