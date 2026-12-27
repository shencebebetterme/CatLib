/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:52:38 +08:00
-/
module

public import CatLib.Classification.Modular.Signatures
public import CatLib.Models.SlTwo.Catalog
public import CatLib.Models.RankTwo.Tables
public import CatLib.Models.RankFive.Verification
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # The twelve based rings of the prime low-rank classification

Each entry uses the tables and the proofs of the fusion laws of the
corresponding rank. The maps below implement the label changes between
the numerical calculations and those tables.
-/

namespace CatLib

/-- A numbered fusion table together with the unit, dual and ring laws. -/
structure FusionTable.Entry where
  rank : ℕ
  table : FusionTable rank
  unit : Fin rank
  dual : Fin rank → Fin rank
  laws : table.Laws unit dual

def FusionTable.Entry.ofLaws {n : ℕ} {t : FusionTable n} {u d} (h : t.Laws u d) :
    FusionTable.Entry :=
  ⟨n, t, u, d, h⟩

set_option backward.isDefEq.respectTransparency false in
/-- Standard fusion rules in rank two through five. The numbers on
adjoint A₁ models give the level. The final entry is the adjoint
A₂ model at level four. -/
inductive PrimeModularRule
  | fibonacci | cyclicTwo
  | cyclicThree | ising | adjointFive
  | cyclicFour | kleinFour | adjointSeven
  | cyclicFive | suTwoFour | adjointNine | adjointThreeFour
  deriving DecidableEq, Fintype

namespace PrimeModularRule

open ModularData FusionTable

theorem card : Fintype.card PrimeModularRule = 12 := by decide

/-- Entries in the existing model catalogs. -/
def entry : PrimeModularRule → FusionTable.Entry
  | .fibonacci => .ofLaws (RankTwo.table_laws 1)
  | .cyclicTwo => .ofLaws (RankTwo.table_laws 0)
  | .cyclicThree => .ofLaws (RankThree.table_laws .pointed)
  | .ising => .ofLaws (RankThree.table_laws .ising)
  | .adjointFive => .ofLaws (RankThree.table_laws .evenSU2Five)
  | .cyclicFour => .ofLaws (RankFour.Model.table_laws .cyclicFour)
  | .kleinFour => .ofLaws (RankFour.Model.table_laws .kleinFour)
  | .adjointSeven => .ofLaws (RankFour.Model.table_laws .adjointSU2Level7)
  | .cyclicFive => .ofLaws (RankFive.table_laws .vecC5)
  | .suTwoFour => .ofLaws (RankFive.table_laws .su2Level4)
  | .adjointNine => .ofLaws (RankFive.table_laws .adjointSU2Level9)
  | .adjointThreeFour => .ofLaws (RankFive.table_laws .adjointSU3Level4)

/-- Rank, number of invertible simples, number of self-dual simples. -/
def signature : PrimeModularRule → ℕ × ℕ × ℕ
  | .fibonacci => (2, 1, 2)
  | .cyclicTwo => (2, 2, 2)
  | .cyclicThree => (3, 3, 1)
  | .ising => (3, 2, 3)
  | .adjointFive => (3, 1, 3)
  | .cyclicFour => (4, 4, 2)
  | .kleinFour => (4, 4, 4)
  | .adjointSeven => (4, 1, 4)
  | .cyclicFive => (5, 5, 1)
  | .suTwoFour => (5, 2, 5)
  | .adjointNine => (5, 1, 5)
  | .adjointThreeFour => (5, 1, 3)

theorem signature_injective : Function.Injective signature :=
  fun i j => (show ∀ a b, signature a = signature b → a = b by decide) i j

theorem fibonacci_labels :
    Relabels (entry .fibonacci).table (psu2Rule 1) :=
  ⟨Equiv.refl _, by decide +kernel⟩

theorem cyclicTwo_labels :
    Relabels (entry .cyclicTwo).table (FusionTable.ofAdd (ZMod 2)) :=
  ⟨Equiv.refl _, by decide +kernel⟩

theorem cyclicThree_labels :
    Relabels (entry .cyclicThree).table (FusionTable.ofAdd (ZMod 3)) :=
  ⟨Equiv.refl _, by decide +kernel⟩

theorem ising_labels :
    Relabels (entry .ising).table (SlTwo.table 2) :=
  ⟨Equiv.refl _, fun a b c =>
    congrFun (congrFun (congrFun SlTwo.ising_table a) b) c⟩

theorem adjointFive_labels :
    Relabels (entry .adjointFive).table (psu2Rule 2) :=
  ⟨Equiv.refl _, fun a b c =>
    congrFun (congrFun (congrFun SlTwo.evenSU2Five_table a) b) c⟩

theorem cyclicFour_labels :
    Relabels (entry .cyclicFour).table (FusionTable.ofAdd (ZMod 4)) :=
  ⟨Equiv.swap (1 : Fin 4) (2 : Fin 4), by decide +kernel⟩

theorem kleinFour_labels :
    Relabels (entry .kleinFour).table (FusionTable.ofAdd (ZMod 2 × ZMod 2)) :=
  ⟨(finProdFinEquiv (m := 2) (n := 2)).symm, by decide +kernel⟩

theorem adjointSeven_labels :
    Relabels (entry .adjointSeven).table (psu2Rule 3) :=
  ⟨SlTwo.levelSevenEvenLabels, fun a b c =>
    congrFun (congrFun (congrFun SlTwo.levelSevenEven_table a) b) c⟩

theorem cyclicFive_labels :
    Relabels (entry .cyclicFive).table (FusionTable.ofAdd (ZMod 5)) :=
  ⟨Equiv.refl _, by decide +kernel⟩

theorem suTwoFour_labels :
    Relabels (entry .suTwoFour).table (SlTwo.table 4) :=
  ⟨Equiv.refl _, fun a b c =>
    congrFun (congrFun (congrFun SlTwo.levelFour_table a) b) c⟩

theorem adjointNine_labels :
    Relabels (entry .adjointNine).table (psu2Rule 4) :=
  ⟨Equiv.refl _, fun a b c =>
    congrFun (congrFun (congrFun SlTwo.levelNineEven_table a) b) c⟩

theorem adjointThreeFour_labels :
    Relabels (entry .adjointThreeFour).table psu3FourRule :=
  (relabels_reindex (RankFive.table .adjointSU3Level4) adjointLabels).symm

theorem signature_eq (a : PrimeModularRule) :
    ruleSignature a.entry.table = a.signature := by
  cases a
  · exact fibonacci_labels.ruleSignature_eq.trans ruleSignature_psu2Rule_one
  · exact cyclicTwo_labels.ruleSignature_eq.trans ruleSignature_groupRule_zmod_two
  · exact cyclicThree_labels.ruleSignature_eq.trans ruleSignature_groupRule_zmod_three
  · exact ising_labels.ruleSignature_eq.trans ruleSignature_su2Rule_two
  · exact adjointFive_labels.ruleSignature_eq.trans ruleSignature_psu2Rule_two
  · exact cyclicFour_labels.ruleSignature_eq.trans ruleSignature_groupRule_zmod_four
  · exact kleinFour_labels.ruleSignature_eq.trans ruleSignature_groupRule_zmod_two_prod
  · exact adjointSeven_labels.ruleSignature_eq.trans ruleSignature_psu2Rule_three
  · exact cyclicFive_labels.ruleSignature_eq.trans ruleSignature_groupRule_zmod_five
  · exact suTwoFour_labels.ruleSignature_eq.trans ruleSignature_su2Rule_four
  · exact adjointNine_labels.ruleSignature_eq.trans ruleSignature_psu2Rule_four
  · exact adjointThreeFour_labels.ruleSignature_eq.trans ruleSignature_psu3FourRule

/-- Distinct names give non-isomorphic based rings, even across ranks. -/
theorem eq_of_relabels {a b : PrimeModularRule}
    (h : Relabels a.entry.table b.entry.table) : a = b := by
  apply signature_injective
  rw [← signature_eq, ← signature_eq, h.ruleSignature_eq]

end PrimeModularRule
end CatLib
