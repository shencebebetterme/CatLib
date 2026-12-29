/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:14:05 +08:00
-/
module

public import CatLib.Classification.RankFour.Counts
public import CatLib.Classification.RankFour.SPrimeClasses
public import CatLib.Models.RankFour.AdjointE8
public import CatLib.Models.Haagerup.FusionRules
public import CatLib.Models.TambaraYamagami.CyclicClasses
public import CatLib.Models.TwoDTwo.Unitary
public import CatLib.Models.IzumiXu.Catalog

/-! # Existence and separation of all fifteen rank-four rings

A representative is a complex fusion category together with an isomorphism
of its based Grothendieck ring. The ribbon examples supply eight rows.
The remaining seven include the multiplicity-six model on C₃, so the
bounds on global dimension and on multiplicity are both attained.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

namespace Model
/-- A fixed actual categorification of every row of Table 1. -/
def realization (m : Model) : Realization.{1,0,0} ℂ m.table_laws := by
  by_cases h : m.braidAllowed = true
  · exact (m.ribbonExample h).toRealization
  cases m
  case tambaraYamagamiC3 =>
    exact TambaraYamagami.cyclicThreeRow.tensorModel (TambaraYamagami.Cyclic.data (1,1))
  case evenPartSPrime => exact SPrime.standard
  case evenPart2D2 => exact TwoDTwo.realization
  case haagerupH1 => exact Haagerup.h1Realization
  case adjointE8 => exact AdjointE8.realization
  case nearGroupC3Three => exact IzumiXu.realization .three
  case nearGroupC3Six => exact IzumiXu.realization .six
  all_goals exact (h rfl).elim

theorem realizes (m : Model) : m.Represents m.realization.C :=
  ⟨m.realization.identification⟩

theorem rank_realization (m : Model) : Nat.card (SimpleClass m.realization.C) = 4 :=
  (Nat.card_congr m.realization.labels.symm).trans (Nat.card_fin _)

theorem represents_realization_iff (m n : Model) :
    m.Represents n.realization.C ↔ m = n := by
  obtain ⟨_,_,h⟩ := classification_of_rank_four (C := n.realization.C) n.rank_realization
  exact ⟨fun hm => (h m hm).trans (h n n.realizes).symm, fun e => e.symm ▸ n.realizes⟩

end Model

/-- A single rank-four category attains both sharp bounds. -/
theorem simultaneous_maximum :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C),
      Nat.card (SimpleClass C) = 4 ∧
      fusionGlobalFPDim (C := C) ℂ = 24 + 12 * Real.sqrt 3 ∧
      ∃ X : SimpleClass C, fusionMultiplicity ℂ X.rep X.rep X.rep = 6 := by
  exact ⟨IzumiXu.Category .six,inferInstance,IzumiXu.fusionStructure .six,
    (Nat.card_congr (IzumiXu.labels .six).symm).trans (Nat.card_fin _),
    IzumiXu.extremal,IzumiXu.labels .six 3,IzumiXu.table .six 3 3 3⟩

end CatLib.RankFour
