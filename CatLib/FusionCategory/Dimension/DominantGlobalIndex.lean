/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:03:58 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GlobalLagrange
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.FusionCategory.Center.DualDimension
public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.FusionCategory.Grading.FusionQuotients
public import CatLib.FusionCategory.Pointed.QuotientDual

/-! # Global dimension under a dominant tensor functor

Dualization at the tensor unit of the target gives a fully faithful
tensor functor in the opposite direction, up to Morita equivalence.
See Yu, arXiv:2001.00785, Corollary 3.3.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
open FusionCenter BlockMorita
open scoped CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem HaveEquivalentCenters.globalDimension {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] (h : HaveEquivalentCenters ℂ C D)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep) :
    categoricalDimOfIso ℂ s = categoricalDimOfIso ℂ t := by
  obtain ⟨e⟩ := h.nonempty_linearBraidedEquivalence
  exact FusionCenter.categoricalDim_eq_of_centerEquivalence ℂ e.equiv s t

universe u v w
/-- The dimension of the target divides the dimension of the source
of a dominant linear tensor functor between complex fusion categories. -/
theorem IsDominant.globalIndex_isIntegral {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {D : Type w} [Category.{v} D] [FusionCategory ℂ D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [F.Linear ℂ] (dom : IsDominant F)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / categoricalDimOfIso ℂ t) := by
  let := isTensorFunctor_of_fusion ℂ F
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  let p := Retract.refl (𝟙_ D)
  let := blockFusion ℂ p
  obtain ⟨X, B, _, _, _, _, J, _, _, _, _, src, tgt⟩ := dom.exists_column_embedding p F
  have left := (HaveEquivalentCenters.unitBlock (C := D) (k := ℂ)).symm.trans src
  let := faithful_of_fusionTensorFunctor ℂ J
  let := SimpleClass.fintype ℂ B
  let := SimpleClass.fintype ℂ X
  rw [tgt.globalDimension s (simpleDoubleDualIso ℂ), left.globalDimension t (simpleDoubleDualIso ℂ)]
  exact globalLagrange J (Functor.FullyFaithful.ofFullyFaithful J) _ _

end CatLib
