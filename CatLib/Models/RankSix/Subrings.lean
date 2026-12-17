/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.Subrings
public import CatLib.Models.RankSix.Tables
public import CatLib.Models.RankThree.Tables

/-! # Rank-three subrings and tensor generators in the rank-six registry

These are the incidence counts in the rank-six paper's chapter on consequences.
Each embedding is tested against every coefficient, including outputs outside its image.
-/

@[expose] public section

namespace CatLib.RankSix

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hasRankThreeSubring (m : Model) : Prop :=
  ∃ s : Finset (Fin 6), s.card = 3 ∧ (table m).Closed 0 (dual m) s

instance (m : Model) : Decidable (hasRankThreeSubring m) := by
  unfold hasRankThreeSubring
  infer_instance

/-- The census identifiers in the five subring columns of the paper. -/
def ambientModels : RankThree.Model → List Model
  | .pointed => [.m1_6, .m1_11, .m1_14, .m1_15]
  | .ising => [.m1_3, .m1_20, .m1_36, .m2_14, .m2_75, .m2_94, .m4_91,
       .m8_1660]
  | .repS3 => [.m1_4, .m1_21, .m1_30, .m1_32, .m1_37, .m3_141]
  | .evenE6 => [.m2_2, .m2_14, .m2_40, .m2_53, .m2_75, .m2_97, .m2_127,
       .m4_322, .halfE6Extension]
  | .evenSU2Five => [.m1_23, .m1_38]

theorem contains_iff_listed (m : Model) (a : RankThree.Model) :
    (table m).Contains (RankThree.table a) ↔ m ∈ ambientModels a := by
  cases m <;> cases a <;> decide +kernel

private theorem rankThree_iff_listed (m : Model) :
    hasRankThreeSubring m ↔ ∃ a, m ∈ ambientModels a := by
  cases m <;> decide +kernel

/-- Closed three-element subsets occur in exactly 27 of the 61 tables. -/
theorem rank_three_subring_count :
    (Finset.univ.filter hasRankThreeSubring).card = 27 := by
  rw [Finset.filter_congr (fun m _ => rankThree_iff_listed m)]
  decide +kernel

/-- The rank-three models account for every rank-six registry entry with such a subring. -/
theorem rank_three_subring_types : ∀ m, hasRankThreeSubring m ↔
    ∃ a : RankThree.Model, (table m).Contains (RankThree.table a) := by
  intro m
  exact (rankThree_iff_listed m).trans (exists_congr fun a => (contains_iff_listed m a).symm)

/-- Counts of distinct ambient tables containing each of the five based rings. -/
theorem rank_three_incidence :
    [RankThree.Model.pointed, .ising, .repS3, .evenE6, .evenSU2Five].map
      (fun a => (Finset.univ.filter fun m : Model => (table m).Contains (RankThree.table a)).card) =
      [4, 8, 6, 9, 2] := by
  simp_rw [Finset.filter_congr (fun m _ => contains_iff_listed m _)]
  decide +kernel

/-- The simples whose individual multiplication matrices have only zero and one entries. -/
def multiplicityFreeSimples (m : Model) : Finset (Fin 6) :=
  Finset.univ.filter fun i => ∀ j k, table m i j k ≤ 1

private def singleGeneratorRows : List Model :=
  [.m1_1, .m1_4, .m1_6, .m1_7, .m1_9, .m1_10, .m1_11,
   .m1_15, .m1_21, .m1_23, .m1_24, .m1_26, .m1_30, .m1_34,
   .m1_36, .m1_37, .m1_38, .m2_14, .m2_34, .m2_40, .m2_75,
   .m2_97, .m2_98, .m2_124, .m2_128, .m2_140, .m2_143, .m2_144,
   .m3_47]

private def jointGeneratorRows : List Model :=
  [.m1_1, .m1_3, .m1_4, .m1_6, .m1_7, .m1_9, .m1_10,
   .m1_11, .m1_14, .m1_15, .m1_20, .m1_21, .m1_23, .m1_24,
   .m1_26, .m1_30, .m1_32, .m1_34, .m1_36, .m1_37, .m1_38,
   .m2_14, .m2_34, .m2_40, .m2_75, .m2_97, .m2_98, .m2_124,
   .m2_128, .m2_140, .m2_143, .m2_144, .m3_47]

private theorem single_generator_iff (m : Model) :
    (∃ i ∈ multiplicityFreeSimples m, (table m).Generates 0 (dual m) {i}) ↔ m ∈ singleGeneratorRows := by
  cases m <;> decide +kernel

private theorem joint_generators_iff (m : Model) :
    (table m).Generates 0 (dual m) (multiplicityFreeSimples m) ↔ m ∈ jointGeneratorRows := by
  cases m <;> decide +kernel

/-- The last column in the paper's table of generator cutoffs, for one simple and for a set. -/
theorem multiplicity_free_generators :
    (Finset.univ.filter fun m : Model => ∃ i ∈ multiplicityFreeSimples m,
      (table m).Generates 0 (dual m) {i}).card = 29 ∧
    (Finset.univ.filter fun m : Model =>
      (table m).Generates 0 (dual m) (multiplicityFreeSimples m)).card = 33 := by
  rw [Finset.filter_congr (fun m _ => single_generator_iff m),
    Finset.filter_congr (fun m _ => joint_generators_iff m)]
  decide +kernel

end CatLib.RankSix
