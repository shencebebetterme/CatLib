/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:32:03 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.General
public import CatLib.Classification.RankFive.Realizations
public import CatLib.FusionCategory.Grothendieck.RealizationResize

/-! # Realization and exact counting of the nine integral fusion rules

The quotient identifies complex fusion categories with the same
multiplication table up to permutation of their simples. In particular,
the two tables of order eight give distinct classes, and so do the two
of order twenty-four.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v

/-- The integral sublist can also be read from spectral radii alone. -/
theorem mem_integralTensorModels_iff (m : Model) :
    m ∈ integralTensorModels ↔ ∀ i, ∃ z : ℤ, (table m).fpDim i = z := by
  refine ⟨integralTensor_dimensions,fun hi => ?_⟩
  let P := realization m
  obtain ⟨s,⟨mem,e⟩,_⟩ :=
    Integral.classification.mp ⟨P.rank,P.relabels.integral_iff.mpr hi⟩
  exact eq_of_isomorphic (e.symm.trans P.relabels) ▸ mem

/-- Exact table recognition with the input numbering retained. -/
theorem integral_realization_iff {t : FusionTable 5} {a d} (h : t.Laws a d) :
    (∃ P : Realization.{u,v} ℂ h, IsIntegralFusion (C := P.C) ℂ) ↔
      ∃ m ∈ integralTensorModels, t.Isomorphic (table m) := by
  constructor
  · rintro ⟨P,int⟩
    obtain ⟨m,⟨mem,e⟩,_⟩ := Integral.classification.mp ⟨P.rank,int⟩
    exact ⟨m,mem,P.relabels.symm.trans e⟩
  · rintro ⟨m,mem,e⟩
    let P := ((realization m).relabel h (Relabels.symm e)).resize.{u,v}
    exact ⟨P,(P.relabels.trans e).integral_iff.mpr (integralTensor_dimensions mem)⟩

/-- Among the nine integral tables, exactly two cannot carry a braiding. -/
theorem integral_without_braiding (m : Model) :
    (m ∈ integralTensorModels ∧ ¬ Nonempty (BraidedRealization.{1,0} ℂ (table_laws m))) ↔
      m = .tyC4 ∨ m = .lpr24 := by
  rw [← mem_braidedModels_iff]
  revert m
  decide +kernel

/-- The universe-independent family of all integral rank-five categories. -/
def Integral.family (P : FusionModel.{u,v,0} ℂ) : Prop :=
  Nat.card (SimpleClass P.carrier) = 5 ∧ IsIntegralFusion (C := P.carrier) ℂ

theorem Integral.supported (P : FusionModel.{u,v,0} ℂ) :
    Integral.family P ↔ Entry.Supported (fun m : integralTensorModels => entry m.val) P := by
  rw [Entry.supported_iff_relabels]
  change (Nat.card (SimpleClass P.carrier) = 5 ∧ IsIntegralFusion (C := P.carrier) ℂ) ↔
    ∃ m : integralTensorModels, Relabels (categoryRule ℂ P.carrier) (table m.val)
  rw [Integral.classification]
  constructor
  · rintro ⟨m,⟨mem,h⟩,_⟩
    exact ⟨⟨m,mem⟩,h⟩
  · rintro ⟨⟨m,mem⟩,h⟩
    exact unique_model ⟨m,mem,h⟩

/-- Identify actual categories modulo isomorphism of fusion rules with
the nine rows. The inverse uses the marked tensor models. -/
def integralRules :
    Quotient (FusionModel.ruleRelation Integral.family.{u,v}) ≃ ↥integralTensorModels :=
  Entry.ruleClasses _ (entries_restricted _) Integral.supported
    (fun m => (realization m.val).resize.{u,v})

theorem integral_rule_count :
    Nat.card (Quotient (FusionModel.ruleRelation Integral.family.{u,v})) = 9 := by
  rw [Nat.card_congr integralRules, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact integralTensorModels_card

end CatLib.RankFive
