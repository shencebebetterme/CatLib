/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:05:19 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Candidates
public import CatLib.Models.TambaraYamagami.CatalogBraidings

/-! # The integral rank-five sieve for braided fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

theorem no_cyclic_four (h : Relabels (categoryRule ℂ C) (table .tyC4)) : False := by
  obtain ⟨e,ht⟩ := h.exists_categoryTable
  exact TambaraYamagami.cyclicFour_no_braided.false
    (BraidedRealization.ofTable ℂ (table_laws .tyC4) C e ht)

/-- All branches remaining after arithmetic and the Tambara–Yamagami test. -/
theorem sieve (rank : Nat.card (SimpleClass C) = 5) (int : IsIntegralFusion (C := C) ℂ) :
    (∃ r : IntegralRule, Relabels (categoryRule ℂ C) r.table ∧
      fusionGlobalFPDim (C := C) ℂ = r.order) ∨
    Relabels (categoryRule ℂ C) (table .lpr24) ∨ ∃ q, Nonempty (Witness C q) := by
  obtain ⟨p,u,x,e,h,unit,tab,dim,total⟩ := exists_labelled rank int
  have tr := Codegree.trace_four_mod_three (int.isWeaklyIntegral ℂ) e
  rw [tab] at tr
  rcases cases_of_labelled h unit tab dim total tr with ⟨m,rel,registered⟩ | rare
  · rcases registered with ⟨j,rfl,ord⟩ | rfl | rfl
    · exact .inl ⟨j,rel,total.trans (congrArg Nat.cast ord)⟩
    · exact (no_cyclic_four rel).elim
    · exact .inr (.inl rel)
  · exact .inr (.inr rare)

end CatLib.RankFive.Integral
