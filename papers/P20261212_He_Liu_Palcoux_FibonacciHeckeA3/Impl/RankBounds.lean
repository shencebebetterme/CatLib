/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankFifteen
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankFifteenSecond
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # The rank restrictions and separation in Theorem 1.1

The nine induced-unit vectors leave seven pairs of ranks once the two
rank-fifteen restrictions are imposed. This is an upper bound on pairs
of ranks. Counting module categories requires the additional lift and
transport arguments of §§6–9.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Each remaining fixed vector corresponds to a unique row of Table 1. -/
theorem IsFixed.unique_row {v : Fin 29 → ℕ} (h : IsFixed v) (hne : dualRank v ≠ 15) :
    ∃! r : Row, r.moduleRank = heckeRank v ∧ r.rank = dualRank v := by
  obtain ⟨i, rfl⟩ := isFixed_iff.mp h
  rw [(rank_table i).1, (rank_table i).2.1]
  rw [(rank_table i).2.1] at hne
  have exhaustive : ∀ j : Fin 9, ![7,8,15,8,7,12,12,15,24] j ≠ 15 →
      ∃ r : Row, r.moduleRank = ![2,4,6,8,10,12,16,18,24] j ∧
        r.rank = ![7,8,15,8,7,12,12,15,24] j := by decide +kernel
  obtain ⟨r, hr⟩ := exhaustive i hne
  exact ⟨r, hr, fun s hs => (show ∀ a b : Row, a.moduleRank = b.moduleRank → a = b by
    decide +kernel) s r (hs.1.trans hr.1.symm)⟩

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

/-- The residual restriction data for the module of candidate rank six.
The objects are the restrictions of labels `9, 4, 15`. -/
structure SixPivots (D : Type*) [Category* D] [FusionCategory ℂ D] where
  p : PivotalStructure D
  R : D
  S : D
  T : D
  dualT : T ≅ Tᘁ
  rr : nonunitHomRank R R = 3
  rs : nonunitHomRank R S = 3
  rt : nonunitHomRank R T = 1
  ss : nonunitHomRank S S = 6
  st : nonunitHomRank S T = 5
  tt : nonunitHomRank T T = 19
  support : ∀ i : SimpleClass D, i ≠ fusionUnitClass ℂ →
    0 < Module.finrank ℂ (i.rep ⟶ R) + Module.finrank ℂ (i.rep ⟶ T)
  ind : ∀ i : SimpleClass D, i ≠ fusionUnitClass ℂ →
    secondIndicator p i.rep = (Module.finrank ℂ (i.rep ⟶ S) : ℂ)

/-- The two exclusions of Proposition 10.1 imply the seven possible rank
pairs. The hypotheses on `D` are the overlap identity and only the parts
of the two restriction calculations used by the obstructions. -/
theorem rank_pairs {v : Fin 29 → ℕ} (h : IsFixed v)
    (rank : Nat.card (SimpleClass D) = dualRank v)
    (six : heckeRank v = 6 → Nonempty (SixPivots D))
    (eighteen : heckeRank v = 18 → Nonempty (EighteenPivots D)) :
    ∃! r : Row, r.moduleRank = heckeRank v ∧ r.rank = Nat.card (SimpleClass D) := by
  let := SimpleClass.fintype ℂ D
  rw [rank]
  apply h.unique_row
  intro bad
  have card : Fintype.card (SimpleClass D) = 15 :=
    Nat.card_eq_fintype_card.symm.trans (rank.trans bad)
  have split : heckeRank v = 6 ∨ heckeRank v = 18 := by
    obtain ⟨i,rfl⟩ := isFixed_iff.mp h
    rw [(rank_table i).2.1] at bad
    rw [(rank_table i).1]
    exact (show ∀ j : Fin 9, ![7,8,15,8,7,12,12,15,24] j = 15 →
      ![2,4,6,8,10,12,16,18,24] j = 6 ∨ ![2,4,6,8,10,12,16,18,24] j = 18 by decide) i bad
  rcases split with eq | eq
  · obtain ⟨q⟩ := six eq
    exact rankFifteen_excluded_of_pivots q.p q.R q.S q.T q.dualT q.rr q.rs q.rt
      q.ss q.st q.tt q.support q.ind card
  · obtain ⟨q⟩ := eighteen eq
    have even := q.even_rank
    rw [card] at even
    exact (by decide : ¬ Even 15) even

/-- The seven profiles distinguish tensor equivalence classes, by
transporting the based-ring isomorphism induced by a tensor equivalence. -/
theorem Row.eq_of_tensor_equivalence {r s : Row} {e : Fin r.rank ≃ SimpleClass C}
    {f : Fin s.rank ≃ SimpleClass D} (he : r.Realizes e) (hf : s.Realizes f)
    (F : C ≌ D) [F.functor.Additive] [F.functor.Linear ℂ] [F.functor.Monoidal] :
    r = s := by
  apply Row.eq_of_based_iso he hf (SimpleClass.equivOfEquivalence F)
  intro i j k
  let q := SimpleClass.mapRepIso F.functor
  exact ((fusionMultiplicity_congr ℂ (q i) (q j) (q k)).trans
    (fusionMultiplicity_map ℂ F.functor i.rep j.rep k.rep)).symm

end CatLib.MoritaClassification
