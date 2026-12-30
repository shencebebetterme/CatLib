/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:28:39 +08:00
-/
module

import CatLib.Classification.LowRankPerronCounts

/-! # Tensor classes through rank five, with and without a choice of braiding -/

noncomputable section
open CatLib CatLib.FusionTable CategoryTheory
universe u v

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {I : Type*} (C : I → Type u) [∀ i, Category.{v} (C i)] [∀ i, FusionCategory k (C i)]
    (r : ∀ i, Nat.card (SimpleClass (C i)) ≤ 5) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  finite_tensor_family_of_rank_le_five k C r

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : n ≤ 5) :
    Finite (Quotient (FusionModel.tensorRelation
      (fun P : FusionModel.{u,v} k => Nat.card (SimpleClass P.carrier) = n))) :=
  FusionModel.finite_tensor_of_fixed_rank k hn

example : FusionModel.rankCounts.{u,v} 1 = (1,1,1) := RankOne.counts

example : (RankFour.entry .tambaraYamagamiC3).counts.1 = 4 :=
  RankFour.tensorCounts_of_rule .tambaraYamagamiC3

example : (RankFive.entry .lpr24).counts = (2,0,0) := RankFive.counts_of_rule .lpr24

example : (RankFive.entry .adjointSU2Level8).counts = (2,4,4) :=
  RankFive.counts_of_rule .adjointSU2Level8

example : (RankFive.entry .repFrobenius21).counts = (1,1,1) :=
  RankFive.counts_of_rule .repFrobenius21

example : (RankFive.entry .nearGroupKlein).counts = (2,0,0) :=
  RankFive.counts_of_rule .nearGroupKlein

example : (RankFive.entry .nearGroupC4).counts = (4,0,0) :=
  RankFive.counts_of_rule .nearGroupC4

example : (RankFive.entry .repA5).counts = (1,1,1) :=
  RankFive.counts_of_rule .repA5

example : (RankFive.entry .repAffine20).counts = (1,1,1) :=
  RankFive.counts_of_rule .repAffine20

example : (RankFive.entry .repS4).counts = (2,2,2) :=
  RankFive.counts_of_rule .repS4

example : FusionModel.rankCounts.{u,v} 5 = (45,55,79) :=
  RankFive.counts

example : FusionModel.pseudoUnitaryRankCount.{u,v} 5 = 33 :=
  RankFive.perron_count

example : Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ
    (RankFive.table_laws .izumiEquivariantization))) = 4 :=
  RankFive.tensorCounts_of_rule .izumiEquivariantization

example : RankFive.perronCount .izumiEquivariantization = 2 :=
  RankFive.perronCount_eq .izumiEquivariantization

example : FusionModel.counts.{u,v} LowRankRules.family =
    (115 + 2 * RankFour.perronCount .evenPart2D2,140,220) :=
  LowRankRules.counts

example : FusionModel.pseudoUnitaryCount.{u,v} LowRankRules.family =
    78 + RankFour.perronCount .evenPart2D2 :=
  LowRankRules.perron_total

example : 117 ≤ (FusionModel.counts.{u,v} LowRankRules.family).1 :=
  LowRankRules.tensor_count_lower

example : (FusionModel.counts.{u,v} LowRankRules.family).2 = (140,220) :=
  congrArg Prod.snd LowRankRules.counts

example : (FusionModel.counts.{u,v} (fun P => Nat.card (SimpleClass P.carrier) ≤ 5)).2 = (141,221) :=
  congrArg Prod.snd LowRankRules.counts_through_five

example : (RankFour.entry .adjointE8).counts.1 = 8 :=
  RankFour.tensorCounts_of_rule .adjointE8

example : (RankFour.entry .haagerupH1).counts.1 = 2 :=
  RankFour.tensorCounts_of_rule .haagerupH1

example : (RankFour.entry .nearGroupC3Three).counts.1 = 4 :=
  RankFour.tensorCounts_of_rule .nearGroupC3Three

example : (RankFour.entry .nearGroupC3Six).counts.1 = 4 :=
  RankFour.tensorCounts_of_rule .nearGroupC3Six

example : RankFour.perronCount .haagerupH1 = 1 :=
  RankFour.perronCount_eq .haagerupH1

example : FusionModel.pseudoUnitaryRankCount.{u,v} 1 = 1 :=
  RankOne.perron_count

example : FusionModel.pseudoUnitaryRankCount.{u,v} 2 = 3 :=
  RankTwo.perron_count

example : FusionModel.pseudoUnitaryRankCount.{u,v} 3 = 11 :=
  RankThree.perron_count

example : RankFour.perronCount .adjointE8 = 2 :=
  RankFour.perronCount_eq .adjointE8

example : RankFive.perronCount .adjointSU2Level8 = 1 :=
  RankFive.perronCount_eq .adjointSU2Level8

example : 80 ≤ FusionModel.pseudoUnitaryCount.{u,v}
    (fun P => Nat.card (SimpleClass P.carrier) ≤ 5) := by
  rw [LowRankRules.perron_count_through_five]
  exact Nat.add_le_add_left LowRankRules.perron_count_lower 1

#print axioms fusion_bounds_of_rank_le_five
#print axioms FusionModel.finite_tensor_of_fixed_rank
#print axioms RankOne.counts
#print axioms RankFour.counts
#print axioms RankFive.counts
#print axioms RankFive.perron_count
#print axioms LowRankRules.counts_through_five
#print axioms LowRankRules.tensor_count_lower
#print axioms Realization.pseudoUnitaryCount_eq_one
#print axioms RankFour.tensorCounts_factor
#print axioms RankFour.perron_degree
#print axioms RankFive.perron_degree
#print axioms LowRankRules.perron_total
#print axioms LowRankRules.perron_count
#print axioms LowRankRules.perron_count_through_five
