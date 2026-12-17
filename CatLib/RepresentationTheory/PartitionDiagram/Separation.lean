/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:03:48 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Gluing
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Ring.Nat

/-! # Detecting partition diagrams at a large integer parameter

Color each block distinctly. The resulting row and column detect precisely
the refinements of a prescribed diagram. In particular equality between two
glued diagrams, including their numbers of closed components, can be checked
in one sufficiently large ordinary symmetric group.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical

variable {A B : Type*} [Finite A] [Finite B]

theorem realizes (S : Setoid (A ⊕ B)) {n : ℕ} (large : Nat.card (A ⊕ B) ≤ n) :
    ∃ (x : A → Fin n) (y : B → Fin n), Setoid.ker (Sum.elim x y) = S := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite (Quotient S)
  have bound : Fintype.card (Quotient S) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Fintype.card_le_of_surjective _ (Quotient.mk_surjective (s := S))).trans
      (by simpa only [Nat.card_eq_fintype_card] using large)
  let f := Function.Embedding.nonempty_of_card_le bound |>.some
  let g := f ∘ Quotient.mk S
  refine ⟨g ∘ Sum.inl, g ∘ Sum.inr, ?_⟩
  have eq : Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr) = g := by funext i; cases i <;> rfl
  rw [eq]
  exact Setoid.ext fun _ _ => f.injective.eq_iff.trans Quotient.eq

theorem respects_iff {U K : Type*} (P : Setoid U) (v : U → K) :
    Respects P v ↔ P ≤ Setoid.ker v := by
  constructor
  · exact fun h _ _ r => h _ _ r
  · exact fun h _ _ r => h r

/-- A monomial in the loop parameter times a basis diagram. -/
def weighted (n a : ℕ) (P : Setoid (A ⊕ B)) : Matrix (A → Fin n) (B → Fin n) ℕ :=
  n ^ a • matrix (Fin n) ℕ P

omit [Finite A] [Finite B] in
theorem weighted_apply (n a : ℕ) (P : Setoid (A ⊕ B)) (x : A → Fin n) (y : B → Fin n) :
    weighted n a P x y = if P ≤ Setoid.ker (Sum.elim x y) then n ^ a else 0 := by
  simp [weighted, Matrix.smul_apply, matrix, respects_iff]

theorem weighted_le {n a b : ℕ} (large : Nat.card (A ⊕ B) ≤ n) (hn : 1 < n)
    {P Q : Setoid (A ⊕ B)} (h : weighted n a P = weighted n b Q) : P ≤ Q := by
  obtain ⟨x,y,e⟩ := realizes Q large
  have same := congrFun (congrFun h x) y
  rw [weighted_apply, weighted_apply, e, ite_eq_left le_rfl] at same
  by_contra bad
  rw [ite_eq_right bad] at same
  exact (pow_ne_zero b (by omega : n ≠ 0)) same.symm

theorem weighted_injective {n a b : ℕ} (large : Nat.card (A ⊕ B) ≤ n) (hn : 1 < n)
    {P Q : Setoid (A ⊕ B)} (h : weighted n a P = weighted n b Q) :
    a = b ∧ P = Q := by
  obtain rfl := le_antisymm (weighted_le large hn h) (weighted_le large hn h.symm)
  obtain ⟨x,y,e⟩ := realizes P large
  have same := congrFun (congrFun h x) y
  rw [weighted_apply, weighted_apply, e, ite_eq_left le_rfl, ite_eq_left le_rfl] at same
  exact ⟨(pow_right_strictMono₀ hn).injective same, rfl⟩

theorem detect {a b : ℕ} {P Q : Setoid (A ⊕ B)}
    (h : ∀ n, weighted n a P = weighted n b Q) : a = b ∧ P = Q :=
  weighted_injective (le_max_left _ 2) (by omega) (h _)

variable {C : Type*} [Finite C]

omit [Finite B] in
theorem weighted_mul (n a b : ℕ) (P : Setoid (A ⊕ B)) (Q : Setoid (B ⊕ C))
    [Fintype B] [DecidableEq B] :
    weighted n a P * weighted n b Q = weighted n (a + b + loops P Q) (compose P Q) := by
  unfold weighted
  rw [Matrix.smul_mul, Matrix.mul_smul, matrix_mul, Fintype.card_fin, Nat.cast_id,
    smul_smul, smul_smul, pow_add, pow_add, mul_assoc]

end CatLib.PartitionDiagram
