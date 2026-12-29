/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:22:17 +08:00
-/
module

public import CatLib.Classification.RankFive.DegenerateReduction
public import CatLib.Classification.RankFive.MixedDimensions
public import CatLib.FusionCategory.BraidedResize
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.Classification.RankFive.GoldenOrbit
public import CatLib.Classification.RankFive.Modular.Realizability
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization
public import CatLib.FusionCategory.Grothendieck.CategoryRelabeling
public import CatLib.FusionRing.Table.PositiveCharacter
public import CatLib.Models.SlTwo.Catalog
public import CatLib.Models.SlTwo.EvenClassification

/-!
# The unique nonintegral degenerate braided rule of rank five

The Perron dimensions obtained by condensing the transparent line
force the even part of SU(2) at level eight. Conversely that actual
subcategory realizes the table and no braiding on the table can be
nondegenerate.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem identified {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (m : MixedInvolution C) (ni : ¬ IsIntegralFusion (C := C) ℂ) :
    Relabels (categoryTable ℂ m.label) (table .adjointSU2Level8) := by
  obtain ⟨_,a,b⟩ := m.of_nonintegral ni
  have c := m.swap_dimension.trans b
  have dims : (categoryTable ℂ m.label).fpDim = GoldenOrbit.dims := by
    funext i
    rw [categoryTable_fpDim,GoldenOrbit.dims_eq]
    have u := fusionFPDim_rep_of_invertible ℂ (m.label 0) ((m.inv 0).mpr (by decide))
    have g := fusionFPDim_rep_of_invertible ℂ (m.label 1) m.point
    fin_cases i
    · exact u
    · exact g
    · exact a
    · exact b
    · exact c
  have laws := categoryTable_laws ℂ m.label
  rw [← m.unit,m.label.symm_apply_apply] at laws
  apply GoldenOrbit.classification laws (dims ▸ laws.fpDim_dimensionCharacter)
  let f := m.swap.some.inv
  have nz : f ≠ 0 := by
    intro z
    have h : f ≫ m.swap.some.hom = 𝟙 _ := m.swap.some.inv_hom_id
    rw [z,Limits.zero_comp] at h
    exact id_nonzero (m.label 4).rep h.symm
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,nz⟩

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- The degenerate nonintegral case, in arbitrary universes. -/
theorem adjointEight_of_degenerate (rank : Nat.card (SimpleClass C) = 5)
    (deg : ¬ IsMugerNondegenerate C) (ni : ¬ IsIntegralFusion (C := C) ℂ) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level8) := by
  obtain ⟨D,c,b,⟨E⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ C
  let := SimpleClass.fintype ℂ D
  have rankD := (Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv)).trans rank
  rw [Nat.card_eq_fintype_card] at rankD
  have nd : ¬ IsMugerNondegenerate D := fun h =>
    deg (IsMugerNondegenerate.of_equivalence E.equiv.functor h)
  have n : ¬ IsIntegralFusion (C := D) ℂ := by
    intro h
    apply ni
    let F := E.symm.equiv.functor
    intro V
    rw [← fusionFPDim_map ℂ F (fun U W => (Functor.Monoidal.μIso F U W).symm)
      (Functor.Monoidal.εIso F).symm V]
    exact h _
  obtain ⟨m⟩ := mixed_of_nonintegral rankD nd n
  have eq := identified m n
  rw [← categoryTable_of_equivalence E.equiv m.label] at eq
  exact (categoryTable_relabels ℂ _).symm.trans eq

/-- Realization by the full even subcategory of the SU(2) model. -/
def adjointEight : RibbonRealization.{1,0,0} ℂ (table_laws .adjointSU2Level8) :=
  .ofTable ℂ _ (SlTwo.SU2.EvenPart 8) (SlTwo.SU2.evenLabels 8)
    ((SlTwo.SU2.even_categoryTable 8).trans SlTwo.levelEightEven_table.symm)
    (Transitive.evenRibbon 8)

/-- The level-eight adjoint table forces nonintegrality and degeneracy,
for every choice of associator and braiding. -/
theorem adjointEight_iff :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level8) ↔
      Nat.card (SimpleClass C) = 5 ∧ ¬ IsMugerNondegenerate C ∧ ¬ IsIntegralFusion (C := C) ℂ := by
  refine ⟨fun h => ?_,fun ⟨r,d,n⟩ => adjointEight_of_degenerate r d n⟩
  obtain ⟨p,tab⟩ := h.exists_categoryTable
  have rank : Nat.card (SimpleClass C) = 5 := (Nat.card_congr p.symm).trans (Nat.card_fin _)
  refine ⟨rank,?_,?_⟩
  · exact fun nd =>
      (by decide : Model.adjointSU2Level8 ∉ modularModels) (modular_mem h nd)
  · intro integral
    let := Fintype.ofEquiv (Fin 5) p
    obtain ⟨n,dim⟩ := integral (p 2).rep
    rw [← categoryTable_fpDim ℂ p,tab,GoldenOrbit.fixed_dimension] at dim
    apply Real.goldenRatio_irrational
    refine ⟨(n : ℚ) / 2,?_⟩
    push_cast
    linarith

end CatLib.RankFive
