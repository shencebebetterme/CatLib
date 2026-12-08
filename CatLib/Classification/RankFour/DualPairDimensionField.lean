module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairSignedPresentation
public import CatLib.Classification.RankFour.DualPairCharacterField
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.Classification.RankThree.Codegrees.CodegreeConjugacy

/-! # The two real character fields of a rank-four category with a dual pair -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter IntermediateField
open CatLib.SphericalCover (uniform signedRepIso signScalar uniform_component)
open scoped IntermediateField Classical
namespace CatLib.RankFour.DualPairCover
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
open scoped CatLib.RankFour.DualPairCover.Cover
attribute [local instance] forgetMonoidal

/-- Every spherical dimension in the cover differs by a sign from the dimension
of a chosen lift. -/
theorem signedDimension_mem (K : Subfield ℂ)
    (hd : ∀ i : SimpleClass C, quantumDimension ℂ (lift C i.rep).1.hom ∈ K) (i : SimpleClass (Cover C)) :
    pivotalDimension ℂ (coverPivotal C) i.rep ∈ K := by
  let P := coverPivotal C
  let j := comparison (C := C)
  let : Abelian (SphericalCover (SphericalCover.fourthSquare j)) := abelian C
  obtain ⟨⟨b,l⟩, rfl⟩ := (simpleClasses C).surjective i
  have eq : pivotalDimension ℂ P ((simpleClasses C) (b,l)).rep = pivotalDimension ℂ P (uniform j b l.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover C)).symm
      (pivotalDimension_iso P (signedRepIso j b l))
  rw [eq, coverPivotal_dimension, uniform_component]
  change (FusionCenter.quantumDimensionLinear ℂ l.rep) (signScalar b • j.hom.app l.rep) ∈ K
  rw [map_smul]
  have base : (FusionCenter.quantumDimensionLinear ℂ l.rep) (j.hom.app l.rep) ∈ K := hd l
  cases b <;> simpa [signScalar] using base

/-- Every field containing the canonical lifted dimensions contains
the Frobenius–Perron global dimension downstairs. This uses the signed
simples upstairs and the central FP projector of the spherical cover. -/
theorem globalFPDim_mem_liftDimensionField (K : Subfield ℂ)
    (hd : ∀ i : SimpleClass C, quantumDimension ℂ (lift C i.rep).1.hom ∈ K) :
    (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ K := by
  let : Finite (SimpleClass (Cover C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover C))
  let P := coverPivotal C
  obtain ⟨χ, hχ⟩ := exists_positive_grothendieck_character (C := Cover C)
  have inK := RankThree.globalFPDim_mem_sphericalDimensionField P (coverPivotal_spherical C) χ hχ K (signedDimension_mem C K hd)
  rw [globalFPDim_twice C, Complex.ofReal_mul, Complex.ofReal_ofNat] at inK
  have two : (2 : ℂ) ∈ K := by exact_mod_cast natCast_mem K 2
  have div := K.div_mem inK two
  convert div using 1
  ring


/-- Positive real dimension of the normalized lift of the simple label. -/
def dimension (i : SimpleClass C) : ℂ := quantumDimension ℂ (comparison.hom.app i.rep)

theorem dimension_unit : dimension C (fusionUnitClass ℂ) = 1 := by
  let e := fusionUnitClassRepIso (C := C) ℂ
  have eq := quantumDimension_conjugate ℂ e _ _ ((comparison (C := C)).hom.naturality e.hom)
  change dimension C (fusionUnitClass ℂ) = quantumDimension ℂ (comparison.hom.app (𝟙_ C)) at eq
  rw [eq, comparison_unit]
  exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm leftQuantumTrace_doubleDualUnit).trans (map_one _)

theorem dimension_dual (i : SimpleClass C) : dimension C (fusionDualClass ℂ i) = dimension C i := by
  let e : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) := @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
  have eq := quantumDimension_conjugate ℂ e _ _ ((comparison (C := C)).hom.naturality e.hom)
  change dimension C (fusionDualClass ℂ i) = quantumDimension ℂ (comparison.hom.app (i.repᘁ : C)) at eq
  rw [eq, comparison_mate]
  exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (balanced_simple i.rep)).symm

/-- Multiplicativity on the actual signed tensor channels. -/
theorem dimension_character (i j : SimpleClass C) :
    dimension C i * dimension C j = ∑ k, (signedCoefficient C i j k : ℂ)*dimension C k := by
  simpa [dimension,signedCoefficient,lift] using dimension_product C i j

/-- In a dual-pair numbering, the dimensions have the form (1,v,w,w). -/
theorem dimension_row (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) :
    (fun i => dimension C (x i)) = ![1,dimension C (x 1),dimension C (x 2),dimension C (x 2)] := by
  funext i
  fin_cases i
  · exact u ▸ dimension_unit C
  · rfl
  · rfl
  · have eq := dimension_dual C (x 2)
    rwa [dual] at eq

/-- The field of sphericalization dimensions is at most quadratic and contains
the unsigned Frobenius–Perron codegree. -/
theorem dimensionField_rank (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) :
    let K := adjoin ℚ {dimension C (x 1),dimension C (x 2)}
    FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ 2 ∧ (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ K := by
  let v := dimension C (x 1)
  let w := dimension C (x 2)
  let V : Fin 4 → ℂ := ![1,v,w,w]
  let K := adjoin ℚ {v,w}
  have dim (i) : dimension C (x i) = V i := congrFun (dimension_row C x u dual) i
  obtain ⟨a,b,c,d,e,f,tab,_⟩ := signed_normal_form C x u dual
  have mul (i j) : V i * V j = ∑ k, (dualPairTable a b c d e f i j k : ℂ)*V k := by
    have eq := dimension_character C (x i) (x j)
    rw [← x.sum_comp] at eq
    simp only [dim] at eq
    have coef k := congrFun (congrFun (congrFun tab i) j) k
    simpa only [coef,dualPairTable_intCast] using eq
  have bound := dualPair_character_field a b c d e f v w mul
  refine ⟨bound.1,bound.2,globalFPDim_mem_liftDimensionField C K.toSubfield ?_⟩
  intro i
  obtain ⟨i,rfl⟩ := x.surjective i
  change dimension C (x i) ∈ K
  rw [dim]
  have vm : v ∈ K := subset_adjoin ℚ _ (by simp)
  have wm : w ∈ K := subset_adjoin ℚ _ (by simp)
  fin_cases i
  · exact K.one_mem
  · exact vm
  · exact wm
  · exact wm

/-- The Frobenius–Perron global dimension is an algebraic integer. -/
theorem globalFPDim_integral : IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ) := by
  let B := fusionBasedRingData (C := C) ℂ
  have u := (fusionBasedRingData_isFusion (C := C) ℂ).2
  rw [fusionGlobalFPDim_eq_basedRing]
  apply IsIntegral.sum
  intro i _
  exact (B.toPositiveBasis.fpDim_integral u (B.isTransitive_of_unital u) _).pow 2

/-- An unspherical rank-four category with a dual pair would have a real
quadratic dimension field generated by its unsigned FP codegree. -/
theorem dimensionField_eq_quadratic (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i))
    (none : ¬AdmitsSphericalStructure C) :
    let K := adjoin ℚ {dimension C (x 1),dimension C (x 2)}
    let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    K = ℚ⟮D⟯ ∧ Module.finrank ℚ K = 2 := by
  let K := adjoin ℚ {dimension C (x 1),dimension C (x 2)}
  let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  have irr : ¬∃ q : ℚ, (q : ℂ) = D := by
    rintro ⟨q,eq⟩
    change (q:ℂ) = (fusionGlobalFPDim (C := C) ℂ : ℂ) at eq
    have qr : (q : ℝ) = fusionGlobalFPDim (C := C) ℂ := by exact_mod_cast eq
    have iq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℝ)).mp (show IsIntegral ℤ (q:ℝ) by rw [qr]; exact globalFPDim_integral C)
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
    apply none (spherical_of_weaklyIntegral C ⟨z,?_⟩)
    change (z:ℚ) = q at hz
    rw [← qr,← hz]
    norm_cast
  obtain ⟨fin,bound,mem⟩ := dimensionField_rank C x u dual
  let : FiniteDimensional ℚ K := fin
  have le : ℚ⟮D⟯ ≤ K := adjoin_simple_le_iff.mpr mem
  have integral : IsIntegral ℚ D := (show IsIntegral ℤ D from
    (globalFPDim_integral C).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)).tower_top (A := ℚ)
  have lo := (minpoly.two_le_natDegree_iff integral).mpr irr
  rw [← adjoin.finrank integral] at lo
  have up := IntermediateField.finrank_le_of_le_right le
  change Module.finrank ℚ K ≤ 2 at bound
  have eq : Module.finrank ℚ K = 2 := by omega
  exact ⟨(IntermediateField.eq_of_le_of_finrank_le le (eq.le.trans lo)).symm,eq⟩

end CatLib.RankFour.DualPairCover
