/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Classification.Modular.StandardRules
public import CatLib.Modular.Data.PrimeData
public import CatLib.Classification.Modular.Pointed
public import CatLib.Classification.RankThree.Modular.Mixed
public import CatLib.Classification.RankFour.Modular.Mixed
public import CatLib.Classification.RankFive.Modular.Mixed
public import CatLib.Classification.RankTwo.Modular.NoInvertibles
public import CatLib.Classification.RankThree.Modular.NoInvertibles
public import CatLib.Classification.RankFour.Modular.NoInvertibles
public import CatLib.Classification.RankFive.Modular.NoInvertibles
public import CatLib.Classification.Modular.ModelRules

@[expose] public section

/-!
# The fusion rules of prime modular data of rank at most five

The classification of the fusion rules of modular data with at most five labels splits by the
invertible labels: all labels are invertible (the rule of a group); some label other than the
unit is invertible and some label is not (the mixed case); no label but the unit is invertible
(the hard core).

* `ModularData.IsCongruenceData.forall_or_exists_or_forall_isInvertibleLabel`: the three cases.
* `ModularData.IsCongruenceData.isStandardRule_of_card_le_three`: with two or three labels the
  fusion rule is one of the standard rules.
* `ModularData.IsCongruenceData.isStandardRule_of_hardCore`: prime data with at most five labels
  have a standard rule, granted the two cases of four and five labels without invertible labels
  other than the unit.
* `ModularData.IsCongruenceData.isStandardRule`: the fusion rule of prime modular data with two to
  five labels is one of the twelve standard rules.
-/

namespace ModularData

open CatLib.PrimeModularRule

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

omit [Fintype I] [DecidableEq I] in
/-- The three cases of the classification: all labels are invertible; some label other than the
unit is invertible and some label is not; or no label but the unit is invertible. -/
theorem forall_or_exists_or_forall_isInvertibleLabel (N : I → I → I → ℕ) (dual : I → I)
    (one : I) :
    (∀ x, IsInvertibleLabel N dual one x) ∨
      (∃ g x, g ≠ one ∧ IsInvertibleLabel N dual one g ∧ ¬ IsInvertibleLabel N dual one x) ∨
      ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0 := by
  by_cases hall : ∀ x, IsInvertibleLabel N dual one x
  · exact Or.inl hall
  · obtain ⟨x, hx⟩ := not_forall.mp hall
    by_cases hsome : ∃ g, g ≠ one ∧ IsInvertibleLabel N dual one g
    · obtain ⟨g, hg1, hg⟩ := hsome
      exact Or.inr (Or.inl ⟨g, x, hg1, hg, hx⟩)
    · refine Or.inr (Or.inr fun y hy => ?_)
      by_contra hne
      refine hsome ⟨y, hy, fun z hz => ?_⟩
      by_contra hz0
      exact hne ⟨z, hz, hz0⟩

/-- In the mixed case there are at least three labels. -/
theorem three_le_card_of_mixed (h : IsCongruenceData N dual one S d θ D γ) {g x : I}
    (hg1 : g ≠ one) (hg : IsInvertibleLabel N dual one g)
    (hx : ¬ IsInvertibleLabel N dual one x) : 3 ≤ Fintype.card I := by
  have hx1 : x ≠ one := fun h1 => hx (h1 ▸ h.isInvertibleLabel_one)
  have hxg : x ≠ g := fun h1 => hx (h1 ▸ hg)
  have h3 : ({one, g, x} : Finset I).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hg1.symm, hx1.symm]),
      Finset.card_insert_of_notMem (by simp [hxg.symm]), Finset.card_singleton]
  rw [← h3]
  exact Finset.card_le_univ _

/-- The fusion rule of modular data with two or three labels is one of the standard rules: that
of the group of order `2` or `3`, of `SU(2)` at level `2`, or of the integer spins of `SU(2)` at
level `3` or `5`. -/
theorem isStandardRule_of_card_le_three (h : IsCongruenceData N dual one S d θ D γ)
    (h2 : 2 ≤ Fintype.card I) (h3 : Fintype.card I ≤ 3) : IsStandardRule N := by
  rcases forall_or_exists_or_forall_isInvertibleLabel N dual one with hall | hmix | hcore
  · obtain ⟨hc2, hc3, -, -⟩ := h.fusionRuleEquiv_groupRule_of_pointed hall
    by_cases hc : Fintype.card I = 2
    · exact ⟨.cyclicTwo, (hc2 hc).trans cyclicTwo_labels.symm⟩
    · exact ⟨.cyclicThree, (hc3 (by omega)).trans cyclicThree_labels.symm⟩
  · obtain ⟨g, x, hg1, hg, hx⟩ := hmix
    have hc : Fintype.card I = 3 := le_antisymm h3 (h.three_le_card_of_mixed hg1 hg hx)
    exact ⟨.ising, (h.fusionRuleEquiv_su2Rule_two hc hg1 hg hx).trans ising_labels.symm⟩
  · by_cases hc : Fintype.card I = 2
    · exact ⟨.fibonacci, (h.fusionRuleEquiv_psu2Rule_one hc hcore).trans fibonacci_labels.symm⟩
    · exact ⟨.adjointFive, (h.fusionRuleEquiv_psu2Rule_two (by omega) hcore).trans adjointFive_labels.symm⟩

/-- Prime modular data with two to five labels have one of the standard fusion rules, granted the
two cases without invertible labels other than the unit: four labels give the rule of the integer
spins of `SU(2)` at level `7`, five labels that of the integer spins of `SU(2)` at level `9` or of
`SU(3)` at level `4` modulo its centre. -/
theorem isStandardRule_of_hardCore (h : IsCongruenceData N dual one S d θ D γ)
    (hp : IsPrimeData N one S) (h2 : 2 ≤ Fintype.card I) (h5 : Fintype.card I ≤ 5)
    (hfour : Fintype.card I = 4 → (∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) →
      CatLib.FusionTable.Relabels N (psu2Rule 3))
    (hfive : Fintype.card I = 5 → (∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) →
      CatLib.FusionTable.Relabels N (psu2Rule 4) ∨ CatLib.FusionTable.Relabels N psu3FourRule) :
    IsStandardRule N := by
  by_cases h3 : Fintype.card I ≤ 3
  · exact h.isStandardRule_of_card_le_three h2 h3
  have h45 : Fintype.card I = 4 ∨ Fintype.card I = 5 := by omega
  rcases forall_or_exists_or_forall_isInvertibleLabel N dual one with hall | hmix | hcore
  · obtain ⟨-, -, hc4, hc5⟩ := h.fusionRuleEquiv_groupRule_of_pointed hall
    rcases h45 with hc | hc
    · rcases hc4 hc with h4 | h4
      · exact ⟨.cyclicFour, h4.trans cyclicFour_labels.symm⟩
      · exact ⟨.kleinFour, h4.trans kleinFour_labels.symm⟩
    · exact ⟨.cyclicFive, (hc5 hc).trans cyclicFive_labels.symm⟩
  · obtain ⟨g, x, hg1, hg, hx⟩ := hmix
    rcases h45 with hc | hc
    · exact (h.false_of_card_eq_four_of_mixed hp hc hg hg1 hx).elim
    · exact ⟨.suTwoFour, (h.fusionRuleEquiv_su2Rule_four_of_mixed hp hc hg hg1 hx).trans suTwoFour_labels.symm⟩
  · rcases h45 with hc | hc
    · exact ⟨.adjointSeven, (hfour hc hcore).trans adjointSeven_labels.symm⟩
    · rcases hfive hc hcore with h9 | h9
      · exact ⟨.adjointNine, h9.trans adjointNine_labels.symm⟩
      · exact ⟨.adjointThreeFour, h9.trans adjointThreeFour_labels.symm⟩

/-- **The fusion rules of prime modular data with at most five labels.**  The fusion rule of
prime modular data with two to five labels is one of the twelve standard rules: that of a group
of order at most `5`, of `SU(2)` at level `2` or `4`, of the integer spins of `SU(2)` at level
`3`, `5`, `7` or `9`, or of `SU(3)` at level `4` modulo its centre. -/
theorem isStandardRule (h : IsCongruenceData N dual one S d θ D γ) (hp : IsPrimeData N one S)
    (h2 : 2 ≤ Fintype.card I) (h5 : Fintype.card I ≤ 5) : IsStandardRule N :=
  h.isStandardRule_of_hardCore hp h2 h5
    (fun hc hn => h.fusionRuleEquiv_psu2Rule_three hp hc hn)
    (fun hc hn => h.fusionRuleEquiv_psu2Rule_four_or_psu3FourRule hc hn)

end IsCongruenceData

end ModularData
