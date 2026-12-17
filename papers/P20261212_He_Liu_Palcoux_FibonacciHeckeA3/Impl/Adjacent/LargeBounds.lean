/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:21:35 +08:00
-/
module

public import CatLib.LinearAlgebra.GramNeighbors
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Counting

/-! # A unique root column in each large mixed Gram matrix

In rank ten the root meets two orthogonal rows. In ranks twelve and
sixteen it meets row one, and in the regular action it is isolated.
In each case these rows leave room for just one root column.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions.Model
open Matrix IntegralGram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem regular_root : r24.ForcesRoot := by
  intro J ft F nn gram
  have eq := unitColumn_count_of_neighbors F r24.leftGram r24.root (1 : Fin 24)
    nn gram (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have one : Nat.card {j // IsUnitColumn F r24.root j} = 1 :=
    eq.trans (by decide +kernel)
  obtain ⟨⟨j,hj⟩⟩ := (Nat.card_eq_one_iff_unique.mp one).2
  exact ⟨j,hj⟩

private theorem bounds_of_blocks (r : Model) (force : r.ForcesRoot)
    {n : ℕ} (blocks : Fin n → Fin r.rank)
    (size : (r.leftGram r.root r.root).toNat = n + 1)
    (hne : ∀ a, blocks a ≠ r.root) (meet : ∀ a, r.leftGram r.root (blocks a) ≠ 0)
    (apart : ∀ a b, a ≠ b → r.leftGram (blocks a) (blocks b) = 0) :
    r.ForcesRoot ∧ ∀ (J : Type*) [Fintype J] (F : Matrix (Fin r.rank) J ℤ),
      (∀ i j, 0 ≤ F i j) → F * Fᵀ = r.leftGram →
        Nat.card {j // IsUnitColumn F r.root j} ≤ 1 := by
  refine ⟨force,fun _ _ F pos gram => ?_⟩
  have le := unitColumn_bound F r.leftGram r.root blocks pos gram hne meet apart
  rw [Fintype.card_fin, size] at le
  omega

/-- Every nonnegative integral factorization of the mixed Gram matrix
of a model of rank at least ten has exactly one root column. -/
theorem large_bounds (r : Model) (large : 10 ≤ r.rank) :
    r.ForcesRoot ∧ ∀ (J : Type*) [Fintype J] (F : Matrix (Fin r.rank) J ℤ),
      (∀ i j, 0 ≤ F i j) → F * Fᵀ = r.leftGram →
        Nat.card {j // IsUnitColumn F r.root j} ≤ 1 := by
  cases r
  case r10 =>
    apply bounds_of_blocks .r10 forcesRoot_ten (![1,2] : Fin 2 → Fin 10) <;> decide +kernel
  case r12 =>
    have force := forcesRoot_of_neighbors .r12 (1 : Fin 12)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    apply bounds_of_blocks .r12 force (fun _ : Fin 1 => (1 : Fin 12)) <;> decide +kernel
  case r16 =>
    apply bounds_of_blocks .r16 (forcesRoot_sixteen _ rfl)
      (fun _ : Fin 1 => (1 : Fin 16)) <;> decide +kernel
  case r16' =>
    apply bounds_of_blocks .r16' (forcesRoot_sixteen _ rfl)
      (fun _ : Fin 1 => (1 : Fin 16)) <;> decide +kernel
  case r24 =>
    apply bounds_of_blocks .r24 regular_root (fun _ : Fin 0 => r24.root) <;> decide +kernel
  all_goals exact False.elim ((by decide : ¬ 10 ≤ _) large)

end CatLib.MoritaClassification.Actions.Model
