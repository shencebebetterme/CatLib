/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:57:22 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification
public import CatLib.FusionCategory.Grading.TensorOrder

/-! # The order-two simple in a modular generalized Tambara–Yamagami category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false

theorem simpleTensorOrder_two_of_square {C : Type*} [Category* C] (k : Type*)
    [Field k] [IsAlgClosed k] [FusionCategory k C] (X : C) [Simple X]
    (ni : ¬ IsTensorInvertible X) (f : 𝟙_ C ⟶ X ⊗ X) (hf : f ≠ 0) :
    simpleTensorOrder k X = 2 := by
  have m := simpleTensorOrder_spec k X
  let u := Iso.refl X ⊗ᵢ (ρ_ X).symm
  have le : simpleTensorOrder k X ≤ 2 := m.2 ⟨by decide,f ≫ u.hom,by
    rw [Ne,← cancel_mono u.hom,zero_comp] at hf
    exact hf⟩
  have ne : simpleTensorOrder k X ≠ 1 := by
    intro e
    rw [e] at m
    obtain ⟨g,hg⟩ := m.1.2
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    let : Simple (tensorPowerObject X 1) := Simple.of_iso (ρ_ X)
    let := isIso_of_hom_simple hg
    exact ni (isTensorInvertible_unit.of_iso (asIso g ≪≫ (ρ_ X)))
  have pos := m.1.1
  omega

theorem FusionGrading.unit_in_square_of_four_nonpointed {C : Type*} [Category* C]
    [FusionCategory ℂ C] (dim : fusionGlobalFPDim (C := C) ℂ = 4)
    (np : ¬ IsPointedTensorCategory (C := C)) (X : C) [Simple X] :
    ∃ f : 𝟙_ C ⟶ X ⊗ X, f ≠ 0 := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨Q⟩ := isingBasedRing_of_four_nonpointed dim np
  obtain ⟨e,u,t⟩ := RankThree.model_numbering Q
  obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of X)
  have pos : 0 < categoryTable ℂ e i i 0 := by rw [t]; fin_cases i <;> decide
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let a : (e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep u) ≪≫ fusionUnitClassRepIso ℂ
  let b : (e i).rep ≅ X := eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso X
  refine ⟨a.inv ≫ f ≫ (b ⊗ᵢ b).hom,?_⟩
  rw [Ne,← cancel_mono (b ⊗ᵢ b).hom,zero_comp,← cancel_epi a.inv,comp_zero] at hf
  exact hf

/-- Every simple is self-dual by the Ising table on the cyclic group of order two. -/
theorem FusionGrading.unit_in_square_of_four_nonpointed_over (k : Type)
    [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category.{0} C]
    [FusionCategory k C] (dim : fusionGlobalFPDim (C := C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := C)) (X : C) [Simple X] :
    ∃ f : 𝟙_ C ⟶ X ⊗ X, f ≠ 0 := by
  obtain ⟨e,t⟩ := isingTable_of_four_nonpointed k dim np
  have u := TambaraYamagami.unit_eq_of_fusion k e t
  obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of X)
  have pos : 0 < fusionMultiplicity k (e i).rep (e i).rep (e (.grp 0)).rep := by
    rw [t]
    cases i with
    | grp a => fin_cases a <;> decide
    | duality => decide
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let a : (e (.grp 0)).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep u) ≪≫ fusionUnitClassRepIso k
  let b : (e i).rep ≅ X := eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso X
  refine ⟨a.inv ≫ f ≫ (b ⊗ᵢ b).hom,?_⟩
  rw [Ne,← cancel_mono (b ⊗ᵢ b).hom,zero_comp,← cancel_epi a.inv,comp_zero] at hf
  exact hf

/-- Natale, Lemma 5.4(ii). -/
theorem HasGeneralizedTambaraYamagamiRules.exists_order_two_over (k : Type)
    [Field k] [IsAlgClosed k] [CharZero k] {C : Type 1} [Category.{0} C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C) (nd : IsMugerNondegenerate C) :
    ∃ (X : C) (_ : Simple X), ¬ IsTensorInvertible X ∧ simpleTensorOrder k X = 2 := by
  obtain ⟨S,_,_,_,d,np⟩ := h.exists_pointed_factor_over k nd
  let T := S.centralizer
  obtain ⟨X,n⟩ := not_forall.mp np
  obtain ⟨s,ni⟩ := not_imp.mp n
  let : Simple X.obj := T.simple_underlying X
  have nx : ¬ IsTensorInvertible X.obj := by
    intro inv
    apply ni
    apply (simple_invertible_iff_fpDim_sq_one k X).mpr
    let F := T.property.ι
    rw [← fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm]
    exact (simple_invertible_iff_fpDim_sq_one k X.obj).mp inv
  obtain ⟨f,hf⟩ := FusionGrading.unit_in_square_of_four_nonpointed_over k d np X
  exact ⟨X.obj,inferInstance,nx,simpleTensorOrder_two_of_square k X.obj nx f.hom
    (fun z => hf (ObjectProperty.hom_ext _ z))⟩

/-- Natale, Lemma 5.4(ii). -/
theorem HasGeneralizedTambaraYamagamiRules.exists_order_two {C : Type 1} [Category.{0} C]
    [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C) (nd : IsMugerNondegenerate C) :
    ∃ (X : C) (_ : Simple X), ¬ IsTensorInvertible X ∧ simpleTensorOrder ℂ X = 2 := by
  exact h.exists_order_two_over ℂ nd

end CatLib
