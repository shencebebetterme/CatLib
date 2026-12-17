/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:38:43 +08:00
-/
import CatLib.RepresentationTheory.Projective.ClassificationReduction

open CatLib
open scoped MatrixGroups

universe u v

-- A classification in Type 0 can be used when the field and the group
-- are in unrelated universes. This example discharges the alternating,
-- tabulated and projective special linear branches by their actual tests.
example {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
    (h : IsCentralType k G) {ι : Type} (M : ι → Type) [∀ i, Group (M i)]
    (classify : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
      ∃ i : ι, Nonempty (S ≃* M i))
    (cases : ∀ i : ι, ∀ [Finite (M i)] [IsSimpleGroup (M i)], ¬ IsMulCommutative (M i) →
      Nat.card (M i) ∈ howlettIsaacsTable.map Prod.fst ∨
      (∃ n : ℕ, 5 ≤ n ∧ 2 * Nat.card (M i) = n.factorial) ∨
      (∃ (F : Type) (_ : Field F) (_ : Finite F) (n : ℕ), 3 ≤ n ∧
        Nonempty (M i ≃* PSL(n,F))) ∨ HasHowlettIsaacsPrime.{max u v} (M i)) :
    Group.IsSolvable G := by
  apply h.isSolvable_of_classification M classify
  intro i _ _ obs
  rcases cases i obs.nonabelian with t | ⟨n,hn,order⟩ | ⟨F,_,_,n,hn,⟨e⟩⟩ | p
  · exact (obs.table t).elim
  · exact (obs.alternating n hn order).elim
  · exact ((obs.linear F n (.inl hn)).false e).elim
  · exact p

#print axioms IsCentralType.isSolvable_of_classification
