/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:46:51 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Double
public import CatLib.Models.RankSix.Pointed
import Mathlib.Tactic.FinCases

/-! # Flux representatives and stabilizers for the permutations of three letters

The ordering of all six elements is the ordering used for the existing
rank-six pointed category. Enumeration verifies both directions of the
orbit calculation and the entire centralizer, including the vacuum block.
-/

@[expose] public section
namespace CatLib.TwoCategory.Pointed.Symmetric
open RankSix

abbrev S₃ := Equiv.Perm (Fin 3)
def t : S₃ := Equiv.swap 0 1
def c : S₃ := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Vacuum, transposition and three-cycle in this order. -/
def labels : Fin 3 → S₃ := ![1, t, c]

private theorem perm_cases (x : S₃) : ∃ i, permutationLabels i = x :=
  symmetricDegrees.surjective x

/-- All six permutations occur in the three distinct orbits. -/
def table : FluxTable S₃ (Fin 3) where
  rep := labels
  complete := by
    constructor
    · intro i j h
      obtain ⟨x, e⟩ := isConj_iff_rightArrow.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
      obtain ⟨r, rfl⟩ := perm_cases x
      have check : ∀ i j r, labels i * permutationLabels r = permutationLabels r * labels j →
          i = j := by decide
      exact check i j r e
    · intro C
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
      obtain ⟨r, rfl⟩ := perm_cases x
      have check : ∀ r, ∃ i s, labels i * permutationLabels s =
          permutationLabels s * permutationLabels r := by decide
      obtain ⟨i, s, e⟩ := check r
      exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff_rightArrow.mpr ⟨_, e⟩)⟩

theorem centralizer_t (x : S₃) : x ∈ Stab t ↔ x = 1 ∨ x = t := by
  obtain ⟨r, rfl⟩ := perm_cases x
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact (by decide : ∀ i, permutationLabels i * t = t * permutationLabels i ↔
    permutationLabels i = 1 ∨ permutationLabels i = t) r

theorem centralizer_c (x : S₃) : x ∈ Stab c ↔ x = 1 ∨ x = c ∨ x = c*c := by
  obtain ⟨r, rfl⟩ := perm_cases x
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact (by decide : ∀ i, permutationLabels i * c = c * permutationLabels i ↔
    permutationLabels i = 1 ∨ permutationLabels i = c ∨ permutationLabels i = c*c) r

/-- The three automorphism groups have orders six, two and three. -/
theorem orders (i : Fin 3) : Nat.card (↥(Stab (table.rep i))) = ![6, 2, 3] i := by
  fin_cases i
  · change Nat.card (↥(Subgroup.centralizer ({1} : Set S₃))) = 6
    rw [show Subgroup.centralizer ({1} : Set S₃) = ⊤ by
          ext; simp [Subgroup.mem_centralizer_singleton_iff],
      Nat.card_congr (Subgroup.topEquiv (G := S₃)).toEquiv, ← Nat.card_congr symmetricDegrees,
      Nat.card_fin]
  · change Nat.card (↥(Stab t)) = 2
    change Set.ncard (Stab t : Set S₃) = 2
    rw [show (Stab t : Set S₃) = {1, t} from Set.ext centralizer_t,
      Set.ncard_pair (by decide)]
  · change Nat.card (↥(Stab c)) = 3
    change Set.ncard (Stab c : Set S₃) = 3
    rw [show (Stab c : Set S₃) = {1, c, c*c} from Set.ext centralizer_c,
      Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
        (Set.toFinite _), Set.ncard_pair (by decide)]

end CatLib.TwoCategory.Pointed.Symmetric
