/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:05:19 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Numbering
public import CatLib.Classification.RankFive.Integral.Verification
public import CatLib.FusionCategory.Codegree.TraceCongruence
public import CatLib.FusionCategory.Grothendieck.RelabelInvariants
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

/-- Numbered data at one of the seven residual arithmetic candidates. -/
structure Witness (C : Type*) [Category* C] [BraidedFusionCategory ℂ C] (q : Residual) where
  e : Fin 5 ≃ SimpleClass C
  unit : e 0 = fusionUnitClass ℂ
  rule : categoryTable ℂ e = q.record.rule
  laws : q.record.rule.Laws 0 q.record.flip.atLabel
  dims : ∀ i, fusionFPDim ℂ (e i).rep = q.record.profile.dims i
  total : fusionGlobalFPDim (C := C) ℂ = q.record.profile.total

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
  let r : Record := ⟨p,u,x⟩
  have mem : r ∈ records := mem_records h.profile h.flip h.dual h.entries h.laws
  have tr := Codegree.trace_four_mod_three (int.isWeaklyIntegral ℂ) e
  rw [tab] at tr
  rcases record_cases mem tr with ⟨m,iso,registered⟩ | ⟨q,eq⟩
  · have rel := (categoryTable_relabels ℂ e).symm.trans
      (show Relabels (categoryTable ℂ e) (table m) from tab.symm ▸ iso)
    rcases registered with ⟨j,rfl,ord⟩ | rfl | rfl
    · exact .inl ⟨j,rel,total.trans (congrArg Nat.cast ord)⟩
    · exact (no_cyclic_four rel).elim
    · exact .inr (.inl rel)
  · refine .inr (.inr ⟨q,⟨⟨e,unit,?_,?_,?_,?_⟩⟩⟩)
    · rw [← eq]; exact tab
    · rw [← eq]; exact h.laws
    · rw [← eq]; exact dim
    · rw [← eq]; exact total

end CatLib.RankFive.Integral
