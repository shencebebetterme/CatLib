/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:55:18 +08:00
-/
import CatLib.FusionCategory.Finiteness.CrossedRankFamily

/-! Rank finiteness at independent universe levels over a characteristic zero field. -/

open CatLib CategoryTheory
universe u v w z t
variable (n : ℕ) {I : Type w}

example (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    Finite (Quotient (BraidedRankModel.braidedSetoid.{u,v} n k)) :=
  BraidedRankModel.finite_over k n

example (k G : Type z) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    (X : I → Gauging.Crossed.{v,u} k G)
    (h : ∀ i, Nat.card (SimpleClass (X i).carrier) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T,
      Nonempty (CrossedBraiding.CrossedEquivalence (X j).crossing (X i).crossing) :=
  Gauging.Crossed.finite_family_of_rank_le X h

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : I → Type u) [∀ i, Category.{v} (C i)] [∀ i, FusionCategory k (C i)]
    (h : ∀ i, IsWeaklyIntegralFusion (C := C i) k)
    (r : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  finite_weaklyIntegral_tensor_family_over k C h r

#print axioms exists_bound_weaklyIntegral
#print axioms BraidedRankModel.exists_bound
#print axioms finite_braided_family_of_rank_le_over
#print axioms finite_ribbon_family_of_rank_le_over
#print axioms EquivariantObject.rank_le
#print axioms Gauging.Crossed.finite_classes_of_rank_le
#print axioms Gauging.Crossed.exists_bound
#print axioms CrossedBraiding.exists_gauging_model
#print axioms CrossedBraiding.exists_bound
#print axioms CrossedBraiding.CrossedEquivalence.inverse_lineator_mul
#print axioms CrossedBraiding.CrossedEquivalence.cross_oplax

-- In particular the object universe may be smaller than the hom universe.
example (k G : Type z) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (r : ℕ) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type) [∀ i, Category.{v} (C i)]
      [∀ i, FusionCategory k (C i)] [∀ i, Fintype (SimpleClass (C i))]
      [∀ i, CategoricalGroupAction G (C i)] [∀ i, TensorGroupAction k G (C i)]
      (γ : ∀ i, FusionGrading k (C i) G) (B : ∀ i, CrossedBraiding (γ i)),
      (∀ i, Nat.card (SimpleClass (C i)) = r) →
        ∃ i j, i ≠ j ∧ Nonempty (CrossedBraiding.CrossedEquivalence (B i) (B j)) := by
  obtain ⟨N,h⟩ := CrossedBraiding.exists_bound.{v,0} k G r
  exact ⟨N,fun C _ _ _ _ _ γ B e => h C γ B (fun i => (e i).le)⟩

-- Each of the four universes varies independently.
example (k : Type u) (G : Type t) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    (r : ℕ) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type w) [∀ i, Category.{v} (C i)]
      [∀ i, FusionCategory k (C i)] [∀ i, Fintype (SimpleClass (C i))]
      [∀ i, CategoricalGroupAction G (C i)] [∀ i, TensorGroupAction k G (C i)]
      (γ : ∀ i, FusionGrading k (C i) G) (B : ∀ i, CrossedBraiding (γ i)),
      (∀ i, Nat.card (SimpleClass (C i)) ≤ r) →
        ∃ i j, i ≠ j ∧ Nonempty (CrossedBraiding.CrossedEquivalence (B i) (B j)) :=
  CrossedBraiding.exists_bound.{v,w,u,t} k G r

#print axioms CrossedBraiding.nonempty_crossedEquivalence_reindex_iff
