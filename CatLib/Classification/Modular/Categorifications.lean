/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:20:34 +08:00
-/
module

public import CatLib.Classification.Categorifications
public import CatLib.Classification.Modular.LowRankCounts
public import CatLib.Classification.Pointed.TensorClasses
public import CatLib.Classification.Pointed.Realizations
public import CatLib.Classification.RankFour.FibonacciTimesC2Classes
public import CatLib.Classification.RankFive.Modular.AdjointBraidings

/-! # Categorifications of the fourteen low-rank modular fusion rules

A fusion rule may have a modular model and also have tensor realizations
that admit no braiding. We count all realizations of the rules. In the
second and third columns we allow all braidings, including degenerate ones.
All identifications are by actual linear equivalences of categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable PrimeModularRule SlTwo
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Counts of realizations depend only on the unnumbered based ring. -/
theorem FusionTable.Entry.counts_relabel {a b : Entry} (e : Relabels a.table b.table) :
    a.counts = b.counts :=
  Prod.ext (Nat.card_congr (Realization.tensorClassesRelabel a.laws b.laws e ℂ))
    (Prod.ext (Nat.card_congr (BraidedRealization.braidedClassesRelabel a.laws b.laws e ℂ))
      (Nat.card_congr (RibbonRealization.ribbonClassesRelabel a.laws b.laws e ℂ)))

namespace LowRankModular

/-- Tensor, braided and ribbon classes on a row of the prime catalog. -/
def realizationCounts : PrimeModularRule → ℕ × ℕ × ℕ
  | .cyclicTwo => (2,4,8)
  | .fibonacci => (2,4,4)
  | .cyclicThree => (3,3,3)
  | .ising => (2,8,16)
  | .adjointFive => (3,6,6)
  | .cyclicFour => (4,8,16)
  | .kleinFour => (4,10,30)
  | .adjointSeven => (3,6,6)
  | .cyclicFive => (3,3,3)
  | .suTwoFour => (2,4,8)
  | .adjointNine => (5,10,10)
  | .adjointThreeFour => (3,6,6)

theorem pointed_realization_counts (s : LowRankPointed.Shape) :
    s.rule.entry.counts = (s.tensorCount,s.realizationCounts) :=
  Prod.ext s.tensor_card rfl

open SlTwo.SU2 in
theorem adjoint_realization_counts {a : PrimeModularRule} {ℓ : ℕ}
    (e : Relabels a.entry.table (evenTable ℓ)) (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ) :
    a.entry.counts = ((ℓ+2).totient / 2,(ℓ+2).totient,(ℓ+2).totient) :=
  (Entry.counts_relabel (a := a.entry) (b := .ofLaws (evenTable_laws ℓ)) e).trans
    (Prod.ext (even_tensor_count odd pos)
      (Prod.ext (even_braided_count odd pos) (even_ribbon_count odd pos)))

theorem counts_of_prime_rule (a : PrimeModularRule) :
    a.entry.counts = realizationCounts a := by
  obtain ⟨c₂,c₃,c₄,k₄,c₅⟩ := LowRankPointed.Shape.exact_realization_counts
  cases a
  · exact Prod.ext Fibonacci.card_tensor (Prod.ext Fibonacci.card_braided Fibonacci.card_ribbon)
  · exact (pointed_realization_counts .cyclicTwo).trans (Prod.ext rfl c₂)
  · exact (pointed_realization_counts .cyclicThree).trans (Prod.ext rfl c₃)
  · obtain ⟨t,b,r⟩ := Ising.card_classes
    exact Prod.ext t (Prod.ext b r)
  · exact (adjoint_realization_counts adjointFive_even (by decide) (by decide)).trans (by decide)
  · exact (pointed_realization_counts .cyclicFour).trans (Prod.ext rfl c₄)
  · exact (pointed_realization_counts .kleinFour).trans (Prod.ext rfl k₄)
  · exact (adjoint_realization_counts adjointSeven_even (by decide) (by decide)).trans (by decide)
  · exact (pointed_realization_counts .cyclicFive).trans (Prod.ext rfl c₅)
  · exact Prod.ext LevelFour.card_tensor (Prod.ext LevelFour.card_braided LevelFour.card_ribbon)
  · exact (adjoint_realization_counts adjointNine_even (by decide) (by decide)).trans (by decide)
  · exact Prod.ext AdjointThreeFour.card_tensor
      (Prod.ext AdjointThreeFour.card_braided AdjointThreeFour.card_ribbon)

theorem counts_of_four_rule (i : Fin 5) :
    (rows 4 i).counts = ![(4,8,16),(4,10,30),(3,6,6),(4,16,32),(3,10,10)] i := by
  fin_cases i
  · exact counts_of_prime_rule .cyclicFour
  · exact counts_of_prime_rule .kleinFour
  · exact counts_of_prime_rule .adjointSeven
  · exact Prod.ext RankFour.FibonacciTimesC2.card_tensor
      (Prod.ext RankFour.FibonacciTimesC2.card_braided RankFour.FibonacciTimesC2.card_ribbon)
  · exact Prod.ext Fibonacci.Square.card_tensor
      (Prod.ext Fibonacci.Square.card_braided Fibonacci.Square.card_ribbon)

/-- The underlying ring has a modular realization of rank `n`.
This imposes no structure on the given category beyond fusion. -/
def HasModularRule (n : ℕ) (P : FusionModel ℂ) : Prop :=
  ∃ Q : ModularRankModel.{1} n, Nonempty (FusionRulesEquiv ℂ P.carrier Q.carrier)

variable {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5)

include lo hi in
theorem supported_iff (P : FusionModel ℂ) :
    HasModularRule n P ↔ Entry.Supported (rows n) P := by
  let := SimpleClass.fintype ℂ P.carrier
  constructor
  · rintro ⟨Q,d⟩
    obtain ⟨i,t⟩ := model_cover lo hi Q
    exact ⟨i,(categorification_iff_relabels ℂ (rows n i).laws).mpr
      ((FusionRulesEquiv.nonempty_iff_relabels.mp d).trans t)⟩
  · rintro ⟨i,d⟩
    obtain ⟨R⟩ := realized lo hi i
    let := SimpleClass.fintype ℂ R.val.C
    have t := categorification_iff_relabels ℂ (rows n i).laws (C := P.carrier)
    have s := categorification_iff_relabels ℂ (rows n i).laws (C := R.val.C)
    exact ⟨ModularRankModel.ofRow (rows n) (rank lo hi) i R,
      FusionRulesEquiv.nonempty_iff_relabels.mpr
        ((t.mp d).trans (s.mp ⟨R.val.identification⟩).symm)⟩

def categorificationCounts (n : ℕ) : ℕ × ℕ × ℕ :=
  FusionModel.counts.{1,0} (HasModularRule n)

include lo hi in
theorem categorificationCounts_eq_sum :
    categorificationCounts n = ∑ i, (rows n i).counts :=
  Entry.counts_eq_sum (rows n) (separated lo hi) (supported_iff lo hi)

theorem exact_categorification_counts :
    categorificationCounts 2 = (4,8,12) ∧ categorificationCounts 3 = (8,17,25) ∧
    categorificationCounts 4 = (18,50,94) ∧ categorificationCounts 5 = (13,23,27) := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [categorificationCounts_eq_sum (by decide) (by decide)]
  · change ∑ i : Fin 2, (two i).entry.counts = _
    simp_rw [counts_of_prime_rule]
    decide +kernel
  · change ∑ i : Fin 3, (three i).entry.counts = _
    simp_rw [counts_of_prime_rule]
    decide +kernel
  · change ∑ i : Fin 5, (rows 4 i).counts = _
    simp_rw [counts_of_four_rule]
    decide +kernel
  · change ∑ i : Fin 4, (five i).entry.counts = _
    simp_rw [counts_of_prime_rule]
    decide +kernel

/-- Unnumbered models lying over a modular ring of rank two through five. -/
def OnLowRankRule (P : FusionModel ℂ) := ∃ n, 2 ≤ n ∧ n ≤ 5 ∧ HasModularRule n P

abbrev Row := Σ r : Fin 4, Fin (size (r.val + 2))

def row (i : Row) : Entry := rows (i.1.val + 2) i.2

theorem row_card : Fintype.card Row = 14 := by decide +kernel

theorem row_separated : Entry.Separated row := by
  rintro ⟨r, i⟩ ⟨s, j⟩ h
  have e : r = s := by
    obtain ⟨p, _⟩ := h
    have he := Fintype.card_congr p
    change Fintype.card (Fin (rows (r.val+2) i).rank) =
      Fintype.card (Fin (rows (s.val+2) j).rank) at he
    rw [Fintype.card_fin,Fintype.card_fin,rank (by omega) (by omega),
      rank (by omega) (by omega)] at he
    exact Fin.ext (by omega)
  subst s
  exact congrArg (Sigma.mk r) (separated (by omega) (by omega) i j h)

theorem onLowRankRule_iff (P : FusionModel ℂ) : OnLowRankRule P ↔ Entry.Supported row P := by
  constructor
  · rintro ⟨n,h,k,p⟩
    obtain ⟨i,e⟩ := (supported_iff h k P).mp p
    interval_cases n
    · exact ⟨⟨0,i⟩,e⟩
    · exact ⟨⟨1,i⟩,e⟩
    · exact ⟨⟨2,i⟩,e⟩
    · exact ⟨⟨3,i⟩,e⟩
  · rintro ⟨⟨r,i⟩,e⟩
    exact ⟨r.val+2,by omega,by omega,(supported_iff (by omega) (by omega) P).mpr ⟨i,e⟩⟩

/-- These counts include all degenerate braidings and all compatible twists. -/
theorem categorification_total :
    FusionModel.counts.{1,0} OnLowRankRule = (43,98,158) := by
  rw [Entry.counts_eq_sum row row_separated onLowRankRule_iff, Fintype.sum_sigma]
  have eig (r : Fin 4) : (∑ i, (row ⟨r,i⟩).counts) = categorificationCounts (r.val+2) :=
    (categorificationCounts_eq_sum (by omega) (by omega)).symm
  obtain ⟨a,b,c,d⟩ := exact_categorification_counts
  simp_rw [eig]
  rw [Fin.sum_univ_four]
  change categorificationCounts 2 + categorificationCounts 3 +
    categorificationCounts 4 + categorificationCounts 5 = _
  rw [a,b,c,d]
  decide +kernel

end LowRankModular
end CatLib
