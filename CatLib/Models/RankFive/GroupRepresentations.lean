/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:33:32 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Coverage
public import CatLib.Models.RankFive.Groups
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.FusionCategory.Symmetric.IntegerSpherical
public import CatLib.Modular.MugerNondegeneracy

/-! # Symmetric and degenerate ribbon models in rank five

The standard flip and identity twist on finite-dimensional complex
representations give a model for every integral rule. Conjugacy classes
determine the rank and the group order identifies the row.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.IntegralRule
open CategoryTheory FusionTable FiniteGroupRepresentations
attribute [local instance] BraidedFusionCategory.ofExisting Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000


/-- Identify an arbitrary finite group representation table of rank five
by its class number and order. -/
theorem table_of_group (r : IntegralRule) (G : Type) [Group G] [Finite G]
    (classes : Nat.card (ConjClasses G) = 5) (size : Nat.card G = r.order) :
    ∃ e : Fin 5 ≃ SimpleClass (FDRep ℂ G), categoryTable ℂ e = r.table := by
  apply numbering ((rank_eq_classNumber G).trans classes) (integral_of_symmetric_over ℂ)
  rw [FiniteGroupRepresentations.globalFPDim,size]

/-- Concrete representation-theoretic identification with the given table. -/
theorem group_table (r : IntegralRule) :
    ∃ e : Fin 5 ≃ SimpleClass (FDRep ℂ r.group), categoryTable ℂ e = r.table :=
  r.table_of_group r.group r.classNumber r.card_group

/-- The symmetric representation model with the trivial twist. -/
def ribbon (r : IntegralRule) : RibbonRealization.{1,0} ℂ r.laws :=
  RibbonRealization.ofTable ℂ _ (FDRep ℂ r.group) r.group_table.choose
    r.group_table.choose_spec (symmetricRibbon _)

/-- The same model viewed as a linear tensor category. -/
def realization (r : IntegralRule) : Realization.{1,0,0} ℂ r.laws :=
  r.ribbon.toRealization

theorem realized (r : IntegralRule) : Nonempty (RibbonRealization.{1,0} ℂ r.laws) :=
  ⟨r.ribbon⟩

theorem symmetric (r : IntegralRule) : ∀ X Y : r.ribbon.C, Centralizes X Y :=
  fun (X Y : FDRep ℂ r.group) => SymmetricCategory.symmetry X Y

theorem degenerate (r : IntegralRule) : ¬ IsMugerNondegenerate r.ribbon.C := by
  intro h
  have eq (i : Fin 5) : r.ribbon.labels i = fusionUnitClass ℂ :=
    (isMugerNondegenerate_iff ℂ).mp h _ (fun _ => r.symmetric _ _)
  exact (by decide : (0 : Fin 5) ≠ 1) (r.ribbon.labels.injective ((eq 0).trans (eq 1).symm))

theorem realized_degenerate (r : IntegralRule) :
    ∃ P : RibbonRealization.{1,0} ℂ r.laws, ¬ IsMugerNondegenerate P.C :=
  ⟨r.ribbon,r.degenerate⟩

end CatLib.RankFive.IntegralRule
