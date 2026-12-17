/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:05:25 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Separation

/-! # Associativity and relabeling in the partition category

The diagrams for the structural isomorphisms come from bijections. The
two identities for composition keep track of the loop exponent separately
so that they specialize even at parameter zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical

variable {A B C D K R : Type*}

def graph (e : A ≃ B) : Setoid (A ⊕ B) := Setoid.ker (Sum.elim e id)

theorem respects_graph (e : A ≃ B) (x : A → K) (y : B → K) :
    Respects (graph e) (Sum.elim x y) ↔ x = y ∘ e := by
  constructor
  · exact fun h => funext fun i => h (.inl i) (.inr (e i)) rfl
  · rintro rfl
    intro i j h
    have eq : Sum.elim (y ∘ e) y = y ∘ Sum.elim e id := by funext u; cases u <;> rfl
    rw [eq]
    exact congrArg y h

theorem matrix_graph [Zero R] [One R] (e : A ≃ B) (x : A → K) (y : B → K) :
    matrix K R (graph e) x y = if x = y ∘ e then 1 else 0 := by
  simp only [matrix, respects_graph]

theorem weighted_id [Fintype A] (n : ℕ) :
    weighted n 0 (graph (Equiv.refl A)) = 1 := by
  ext x y
  simp [weighted, matrix_graph, Matrix.one_apply]
  split <;> simp_all

theorem weighted_graph_mul (n : ℕ) [Fintype B] (e : A ≃ B) (f : B ≃ C) :
    weighted n 0 (graph e) * weighted n 0 (graph f) = weighted n 0 (graph (e.trans f)) := by
  ext x z
  simp [weighted, Matrix.mul_apply, matrix_graph, Function.comp_def]
  split <;> simp_all

variable [Finite A] [Finite B] [Finite C]

theorem graph_comp (e : A ≃ B) (f : B ≃ C) :
    loops (graph e) (graph f) = 0 ∧ compose (graph e) (graph f) = graph (e.trans f) := by
  let := Fintype.ofFinite B
  apply detect
  intro n
  simpa only [weighted_mul, zero_add] using weighted_graph_mul n e f

@[simp] theorem id_comp (P : Setoid (A ⊕ B)) :
    loops (graph (Equiv.refl A)) P = 0 ∧ compose (graph (Equiv.refl A)) P = P := by
  let := Fintype.ofFinite A
  apply detect
  intro n
  simpa only [weighted_mul, zero_add] using
    (show weighted n 0 (graph (Equiv.refl A)) * weighted n 0 P = weighted n 0 P by
      rw [weighted_id, Matrix.one_mul])

@[simp] theorem comp_id (P : Setoid (A ⊕ B)) :
    loops P (graph (Equiv.refl B)) = 0 ∧ compose P (graph (Equiv.refl B)) = P := by
  let := Fintype.ofFinite B
  apply detect
  intro n
  simpa only [weighted_mul, zero_add] using
    (show weighted n 0 P * weighted n 0 (graph (Equiv.refl B)) = weighted n 0 P by
      rw [weighted_id, Matrix.mul_one])

theorem assoc [Finite D] (P : Setoid (A ⊕ B)) (Q : Setoid (B ⊕ C)) (S : Setoid (C ⊕ D)) :
    loops P Q + loops (compose P Q) S = loops Q S + loops P (compose Q S) ∧
      compose (compose P Q) S = compose P (compose Q S) := by
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  apply detect
  intro n
  simpa only [weighted_mul, zero_add, add_zero] using
    Matrix.mul_assoc (weighted n 0 P) (weighted n 0 Q) (weighted n 0 S)

end CatLib.PartitionDiagram
