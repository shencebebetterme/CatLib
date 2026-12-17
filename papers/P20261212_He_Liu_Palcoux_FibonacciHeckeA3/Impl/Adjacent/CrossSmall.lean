/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:41:01 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.CrossGram
public import CatLib.LinearAlgebra.GramNeighbors

/-! # Unique root columns for mixed actions with small targets

For the endpoint algebra on the actions of ranks two, four and six, and
for either rank-sixteen profile on the rank-four action, every neighbor of
the root has the same row as vertex one. For the regular source the root
is isolated for every target.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions.Model
open Matrix IntegralGram
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private def testVertex (s : Model) : Fin s.rank := ⟨1, by cases s <;> decide⟩

/-- The mixed free-module Gram matrix forces exactly one column supported
simply at the root. No restriction is imposed on the number of columns. -/
theorem small_hom_count (r s : Model)
    (pair : ((r = .r16 ∨ r = .r16') ∧ s = .r4) ∨
      (r = .r12 ∧ (s = .r2 ∨ s = .r4 ∨ s = .r6)) ∨ r = .r24)
    {J : Type*} [Fintype J] (F : Matrix (Fin s.rank) J ℤ)
    (pos : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = r.crossGram s) :
    Nat.card {j // IsUnitColumn F s.root j} = 1 := by
  have entries :
      let G := r.crossGram s
      let p := s.testVertex
      G s.root s.root ≤ 3 ∧ G s.root p ≤ 1 ∧ G s.root s.root - G s.root p = 1 ∧
      ∀ i, i = s.root ∨ G s.root i = 0 ∨ G i i - G p i - (G i p - G p p) = 0 := by
    rcases pair with ⟨rfl|rfl,rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ | rfl
    all_goals first | decide +kernel | cases s <;> decide +kernel
  obtain ⟨norm,meet,diff,neighbors⟩ := entries
  have ne : s.testVertex ≠ s.root := by cases s <;> decide
  rw [unitColumn_count_of_neighbors F _ s.root s.testVertex pos gram ne norm meet neighbors, diff]
  rfl

end CatLib.MoritaClassification.Actions.Model
