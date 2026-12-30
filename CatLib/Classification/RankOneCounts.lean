/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:14:47 +08:00
-/
module

public import CatLib.Classification.RealizedRules
public import CatLib.Classification.SmallRankCounts
public import CatLib.Models.SlTwo.EvenFibers

/-! # The rank-one class

A single simple class forces the unit table. The level-one adjoint
model realizes it, and the unit generates every realization. The three
counts apply to the entire rank-one family without fixing a numbering.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankOne
open CategoryTheory FusionTable SlTwo
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
universe u v

def entry (_ : Unit) : Entry := .ofLaws (evenTable_laws 1)

theorem entries_separated : Entry.Separated entry :=
  fun _ _ _ => Subsingleton.elim _ _

theorem rank_iff_supported (P : FusionModel ℂ) :
    Nat.card (SimpleClass P.carrier) = 1 ↔ Entry.Supported entry P := by
  refine ⟨fun h => ?_, Entry.rank_of_supported _ (fun _ => rfl)⟩
  let := SimpleClass.fintype ℂ P.carrier
  let e : Fin 1 ≃ SimpleClass P.carrier :=
    (Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])).symm
  have eq : categoryTable ℂ e = evenTable 1 := by
    funext i j l
    rw [Subsingleton.elim i (e.symm (fusionUnitClass ℂ)),
      (categoryTable_laws ℂ e).leftUnit, Subsingleton.elim (e.symm (fusionUnitClass ℂ)) 0,
      (evenTable_laws 1).leftUnit]
  exact ⟨(), ⟨(Realization.ofTable ℂ (evenTable_laws 1) P.carrier e eq).identification⟩⟩

local notation "P" => SU2.evenModel 1 (1 : ℂ ≃ₐ[ℚ] ℂ)

def ruleClasses : FusionModel.RuleClasses.{u,v} 1 ≃ Unit :=
  Entry.ruleClassesOfModels entry entries_separated rank_iff_supported fun _ => (P).toRealization

private theorem card_one {α : Type*} (s : Setoid α) (a : α) (h : ∀ x, s.r x a) :
    Nat.card (Quotient s) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk s a⟩⟩
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (s.trans (h x) (s.symm (h y)))

theorem entry_counts : (entry ()).counts = (1,1,1) := by
  have t := card_one (Realization.tensorSetoid ℂ (evenTable_laws 1)) (P).toRealization
    (fun X => (Realization.tensorSetoid_iff X _).mpr (even_one_tensor_model X.labels X.table_eq))
  have b := card_one (BraidedRealization.braidedSetoid ℂ (evenTable_laws 1)) (P).toBraidedRealization
    (fun X => (BraidedRealization.braidedSetoid_iff X _).mpr
      (even_one_braided_model X.labels X.table_eq))
  exact Prod.ext t (Prod.ext b
    ((Nat.card_congr (evenForgetRibbon (by decide : 1 % 2 = 1))).trans b))

theorem counts : FusionModel.rankCounts.{u,v} 1 = (1,1,1) := by
  refine (Entry.counts_eq_sum entry entries_separated rank_iff_supported).trans ?_
  simpa using entry_counts

end CatLib.RankOne
