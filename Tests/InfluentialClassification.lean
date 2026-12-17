/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:20:49 +08:00
-/
import papers.P2002_Ostrik_FusionCategoriesRank2.Main
import papers.P2013_Ostrik_PivotalFusionCategoriesRank3.Main
import papers.P2014_Larson_NonSelfDualRank4.Main
import papers.P2002_Siehler_NearGroupCategories.Main
import papers.P2003_Etingof_Gelaki_Ostrik_DimensionPQ.Main
import papers.P2018_Ostrik_GlobalDimensions.Main
import papers.P2007_Rowell_Stong_Wang_ClassificationOfModularCategories.Main

/-! # Client applications for papers 51–57 -/

open CategoryTheory CatLib CatLib.FusionCenter
open scoped Classical
noncomputable section

section LowRank
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

-- 51. The nonunit coefficient is positive precisely in the Fibonacci case.
example (rank : Fintype.card (SimpleClass C) = 2) (P : RankTwo.Presentation ℂ C) :
    0 < P.n ↔ P.n = 1 := by
  have := P.coefficient_le_one rank
  omega

-- 52. All five rows are realizable and sphericality is automatic.
example (rank : Fintype.card (SimpleClass C) = 3) :
    AdmitsSphericalStructure C ∧ ∀ a, Nonempty (RankThree.UnitaryRealization a) :=
  (RankThree.theorem_1_1 rank).2

variable (e : Fin 4 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (e i) = e (RankFour.pairDual i))

include unit dual in
-- 53. A category with the specified dual pair cannot have any other table.
example (h : ∀ m, categoryTable ℂ e ≠ RankFour.nearGroupC3 m) :
    ∃ m ∈ [0,1], categoryTable ℂ e = RankFour.involutionFamily m := by
  exact (RankFour.dualPair_tables e unit dual).resolve_left fun ⟨m,_,t⟩ => h m t

include unit dual in
-- 54. Positive multiplicity one is impossible with three invertibles.
example : categoryTable ℂ e ≠ RankFour.nearGroupC3 1 := by
  intro t
  have := (RankFour.nearGroupC3_order_control e unit dual t (by decide)).1
  omega

-- 55. Every nonintegral simple has the same squared dimension.
example {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((p * q : ℕ) : ℝ))
    (i : SimpleClass C) (h : ∀ n : ℤ, fusionFPDim ℂ i.rep ≠ n) :
    p = 2 ∧ fusionFPDim ℂ i.rep ^ 2 = (q : ℝ) := by
  obtain ⟨a,b,_⟩ := FusionGrading.nonintegral_two_prime hp hq lt dim i h
  exact ⟨a,b⟩
end LowRank

-- 56. The conjugating automorphism may be the identity throughout.
example {I : Type*} (C : I → Type*) [∀ i, Category* (C i)] [∀ i, FusionCategory ℂ (C i)]
    [∀ i, Fintype (SimpleClass (C i))] {D : ℂ}
    (dim : ∀ i, ∃ e : ∀ j : SimpleClass (C i), j.rep ≅ (doubleDual (C i)).obj j.rep,
      categoricalDimOfIso ℂ e = D) (pu : ∀ i, IsPseudoUnitary (C i)) :
    ∃ B : ℕ, ∀ i, ∀ {n : ℕ} (e : Fin n ≃ SimpleClass (C i)), n ≤ B ∧
      categoryTable ℂ e ∈ boundedFusionTables n B := by
  apply bounded_tables_of_conjugate_dimension C dim
  intro i
  obtain ⟨e,hs⟩ := pu i
  exact ⟨AlgEquiv.refl,pseudoUnitary_conjugate_of_dimension _ e hs⟩

-- In the small-Hom case, the same hypotheses give representatives in the family.
example {I : Type*} (C : I → Type*) [∀ i, Category.{0} (C i)] [∀ i, FusionCategory ℂ (C i)]
    {D : ℂ} (dim : ∀ i, ∃ e : ∀ j : SimpleClass (C i), j.rep ≅ (doubleDual (C i)).obj j.rep,
      categoricalDimOfIso ℂ e = D) (pu : ∀ i, IsPseudoUnitary (C i)) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal := by
  apply finite_tensor_family_of_conjugate_dimension C dim
  intro i
  obtain ⟨e,hs⟩ := pu i
  exact ⟨AlgEquiv.refl,pseudoUnitary_conjugate_of_dimension _ e hs⟩

-- 57. The unnormalized diagonal entry is independent of the ribbon dimension.
example {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [BraidedCategory C] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (rank : Fintype.card (SimpleClass C) = 2) (x : SimpleClass C)
    (hx : x ≠ fusionUnitClass ℂ) : r.sMatrix ℂ x x = -1 :=
  (RankTwo.modular_matrix r hm rank x hx).2.2.2.1

#print axioms RankTwo.Presentation.exists_braiding_of_positive
#print axioms RankTwo.Presentation.coefficient_le_one
#print axioms RankTwo.classification
#print axioms RankTwo.parity_realization
#print axioms RankTwo.fibonacci_realization
#print axioms RankThree.theorem_1_1
#print axioms RankThree.categorification_iff_globalFPDim_eq
#print axioms RankThree.fusionMultiplicity_le_two
#print axioms RankFour.nonselfdual_spherical
#print axioms RankFour.DualPairCover.two_families
#print axioms RankFour.nearGroup_parameter
#print axioms RankFour.SFamily.parameter_le_one
#print axioms RankFour.dualPair_tables
#print axioms category_nearGroup_square
#print axioms RankFour.nearGroupC3_order_control
#print axioms IsWeaklyIntegralFusion.exists_binary_grading
#print axioms FusionGrading.nonintegral_two_prime
#print axioms reciprocal_square_first_moment
#print axioms pseudoUnitary_conjugate_iff_dimension
#print axioms boundedFusionTables_finite
#print axioms bounded_tables_of_conjugate_dimension
#print axioms finite_tensor_family_of_conjugate_dimension
#print axioms RankTwo.Presentation.diagonal_of_modular
#print axioms RankTwo.modular_matrix
