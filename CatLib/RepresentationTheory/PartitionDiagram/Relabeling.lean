/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:17:40 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Category
public import CatLib.RepresentationTheory.PartitionDiagram.Parallel

/-! # Naturality of diagram relabelings

When a bijection merely permutes places in a finite row, composition
with its graph permutes the indices of the matrix. This test also
identifies the loop counts on the two sides of a naturality square.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory
open scoped Classical
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem parallel_graph (e : A ≃ B) (f : C ≃ D) :
    parallel (graph e) (graph f) = graph (e.sumCongr f) := by
  suffices h : ∀ n, weighted n 0 (parallel (graph e) (graph f)) =
      weighted n 0 (graph (e.sumCongr f)) from (detect h).2
  intro n
  ext x y
  have eq : x = y ∘ e.sumCongr f ↔
      x ∘ Sum.inl = (y ∘ Sum.inl) ∘ e ∧ x ∘ Sum.inr = (y ∘ Sum.inr) ∘ f := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨l,r⟩
      funext i
      cases i with
      | inl i => exact congrFun l i
      | inr i => exact congrFun r i
  simp only [weighted, pow_zero, one_smul, matrix_parallel, matrix_graph, eq]
  split_ifs <;> simp_all

theorem graph_natural (P : Setoid (A ⊕ B)) (Q : Setoid (C ⊕ D)) (e : A ≃ C) (f : B ≃ D)
    (h : ∀ (n : ℕ) (x : C → Fin n) (y : D → Fin n),
      matrix _ ℕ P (x ∘ e) (y ∘ f) = matrix _ ℕ Q x y) :
    loops P (graph f) = loops (graph e) Q ∧ compose P (graph f) = compose (graph e) Q := by
  apply detect
  intro n
  have goal : weighted n 0 P * weighted n 0 (graph f) =
      weighted n 0 (graph e) * weighted n 0 Q := by
    ext x y
    have eq (z : C → Fin n) : x = z ∘ e ↔ z = x ∘ e.symm := by
      constructor
      · rintro rfl
        rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      · rintro rfl
        rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    have v := h n (x ∘ e.symm) y
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at v
    simpa [weighted, Matrix.mul_apply, matrix_graph, eq] using v
  simpa only [weighted_mul, zero_add] using goal

variable {k : Type*} [CommRing k] {t : k} {W X Y Z : Row t}

theorem diagram_natural (P : Setoid (W ⊕ X)) (Q : Setoid (Y ⊕ Z)) (e : W ≃ Y) (f : X ≃ Z)
    (h : ∀ (n : ℕ) (x : Y → Fin n) (y : Z → Fin n),
      matrix _ ℕ P (x ∘ e) (y ∘ f) = matrix _ ℕ Q x y) :
    diagram P ≫ relabel f = relabel e ≫ diagram Q := by
  obtain ⟨a,b⟩ := graph_natural P Q e f h
  rw [relabel, relabel, diagram_comp, diagram_comp, a, b]

/-- Check a linear identity on the ordinary partition diagrams. -/
@[elab_as_elim] theorem hom_induction {motive : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ (r : k) a, motive a → motive (r • a))
    (basis : ∀ P, motive (diagram P)) : motive f := by
  change Diagrams k X Y at f
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add _ _ i j => exact add _ _ i j
  | single P a =>
    have e : a • diagram (X := X) (Y := Y) P = Finsupp.single P a := by
      change a • (Finsupp.single P (1:k)) = _
      simp [Finsupp.smul_single]
    rw [← e]
    exact smul a _ (basis P)

end CatLib.PartitionDiagram
