/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:31:21 +08:00
-/
module

public import CatLib.Classification.Modular.BraidedCounts
public import CatLib.Classification.Modular.RelabelClasses
public import CatLib.FusionCategory.Grothendieck.RealizationRules
public import CatLib.Models.RankFive.Verification

/-! # Rank-five model tables supporting a modular ribbon -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Forget the modular classification parameters and retain only the fusion rule. -/
def modularModel : Fin 4 → Model :=
  ![.vecC5,.su2Level4,.adjointSU2Level9,.adjointSU3Level4]

def modularModels : Finset Model := Finset.univ.image modularModel

theorem modularModel_table (i : Fin 4) :
    Relabels (LowRankModular.rows 5 i).table (table (modularModel i)) := by
  fin_cases i <;> exact Relabels.refl _

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]

theorem modular_cover (rank : Nat.card (SimpleClass C) = 5) (nd : IsMugerNondegenerate C) :
    ∃ m ∈ modularModels, Relabels (categoryRule ℂ C) (table m) := by
  obtain ⟨i,hi,_⟩ := LowRankModular.nondegenerate_unique (by decide : 2 ≤ 5) le_rfl nd rank
  exact ⟨modularModel i, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    hi.trans (modularModel_table i)⟩

theorem modular_mem {m : Model} (rel : Relabels (categoryRule ℂ C) (table m))
    (nd : IsMugerNondegenerate C) : m ∈ modularModels := by
  have rank := (Nat.card_congr rel.choose).trans (Nat.card_fin _)
  obtain ⟨a,mem,t⟩ := modular_cover rank nd
  exact (eq_of_isomorphic (t.symm.trans rel)) ▸ mem

/-- Realizability by a modular category is equivalent to membership in the four rows. -/
theorem mem_modularModels_iff (m : Model) :
    m ∈ modularModels ↔ Nonempty (RibbonRealization.Modular.{1,0} (table_laws m)) := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨P⟩ := LowRankModular.realized (by decide : 2 ≤ 5) le_rfl i
    exact ⟨P.val.relabel _ (modularModel_table i), P.property⟩
  · rintro ⟨P⟩
    let := BraidedFusionCategory.ofExisting ℂ P.val.C
    exact modular_mem P.val.relabels (P.val.ribbon.isMugerNondegenerate_of_isModular ℂ P.property)

end CatLib.RankFive
