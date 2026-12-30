/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:36:05 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.Reduction
public import CatLib.Models.RankFive.GroupRecognition
public import CatLib.TensorCategory.Equivalence.BraidedModels

/-! # The two braided and ribbon classes of the S₄ table

The ordinary group category and the equivariantized three-fermion
category are separated by the twist on an induced nonunit line.
Diagonal support makes the forgetful map on ribbon classes bijective.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
open FusionTable TensorCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
attribute [local instance] BraidedFusionCategory.ofExisting

local notation "R" => IntegralRule.repS4
local notation "T" => RankFive.table RankFive.Model.repS4

theorem recognized : (R).Recognized := by
  intro G g fin order z c
  exact symmetric_four_of_centerless z c order

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
include h

theorem braided_normal_form :
    ∃! b, Nonempty (LinearBraidedEquivalence ℂ C (Model b)) :=
  LinearBraidedEquivalence.existsUnique_model Model model_separated (braided_model h)

theorem ribbon_normal_form (s : RibbonStructure C) :
    ∃! b, IsRibbonEquivalent ℂ s.θ (symmetry b).ribbon.θ :=
  (s.existsUnique_model_iff_of_unique_pivot Model ℂ (fun i => (symmetry i).ribbon)
    (support.unique_pivot h)).mpr (braided_normal_form h)

theorem ordinary_iff :
    Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ (R).group)) ↔
    ∀ X Y : C, Centralizes X Y := by
  refine ⟨fun ⟨E⟩ X Y => ?_,fun s => (R).ordinary h support s recognized⟩
  exact (centralizes_map_iff E.equiv.functor X Y).mp (centralizes_of_symmetric _ _)

end

theorem model_ordinary_iff (b : Bool) :
    Nonempty (LinearBraidedEquivalence ℂ (Model b) (FDRep ℂ (R).group)) ↔ b = false := by
  have test (t : Bool) (E : LinearBraidedEquivalence ℂ (Model t) (FDRep ℂ (R).group)) :
      t = false := by
    let := support.unique_pivot (model_table t).choose_spec
    let K := symmetry t
    let X := K.induced Klein.x
    let F := E.equiv.functor
    have eq : K.ribbon.θ.hom.app X = 𝟙 X := by
      apply F.map_injective
      exact (K.ribbon.map_of_unique_pivot (R).ribbon.ribbon F X).trans (F.map_id X).symm
    have ne : 𝟙 X ≠ 0 := by
      intro z
      have d := fusionFPDim_of_isZero ℂ ((Limits.IsZero.iff_id_eq_zero _).mpr z)
      rw [show X = K.induced Klein.x from rfl, K.induced_dimension] at d
      exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) d
    have s := K.induced_twist Klein.x
    rw [RankFour.RepA4.diagonal,ite_eq_right (by decide : Klein.x ≠ 1)] at s
    have ht : (RankFour.RepA4.spin t : ℂ) = 1 := smul_left_injective ℂ ne
      (s.symm.trans (eq.trans (one_smul ℂ _).symm))
    exact RankFour.RepA4.spin_injective (Units.ext ht)
  refine ⟨fun h => test _ h.some,fun h => ?_⟩
  obtain ⟨a,⟨E⟩⟩ := braided_model (R).group_table.choose_spec
  rw [h,← test a E.symm]
  exact ⟨E.symm⟩

theorem models : BraidedModels realization :=
  ⟨fun Q => braided_model Q.table_eq, model_separated⟩

def braidedClasses :
    Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repS4)) ≃ Bool :=
  models.braidedClasses

def ribbonClasses :
    Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repS4)) ≃ Bool :=
  models.ribbonClasses support

theorem card_braided :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repS4))) = 2 :=
  models.card_braided.trans (by simp)

theorem card_ribbon :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repS4))) = 2 :=
  (models.card_ribbon support).trans (by simp)

theorem forgetRibbon_bijective :
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repS4)) :=
  models.forget_bijective support

end CatLib.RankFive.RepS4
