/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:16:40 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.GluingLaws
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Juxtaposition of partition diagrams

The matrix of a juxtaposition is the Kronecker product under restriction
of colorings to the two rows. Separating diagrams by colorings then gives
the interchange law with its precise loop count.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical
variable {A B C D E F K : Type}

def parallel (P : Setoid (A ⊕ B)) (Q : Setoid (C ⊕ D)) :
    Setoid ((A ⊕ C) ⊕ (B ⊕ D)) :=
  Setoid.ker (Sum.elim
    (Sum.elim (fun a => Sum.inl (Quotient.mk P (.inl a)))
      (fun c => Sum.inr (Quotient.mk Q (.inl c))))
    (Sum.elim (fun b => Sum.inl (Quotient.mk P (.inr b)))
      (fun d => Sum.inr (Quotient.mk Q (.inr d)))))

theorem respects_parallel (P : Setoid (A ⊕ B)) (Q : Setoid (C ⊕ D))
    (x : A ⊕ C → K) (y : B ⊕ D → K) :
    Respects (parallel P Q) (Sum.elim x y) ↔
      Respects P (Sum.elim (x ∘ Sum.inl) (y ∘ Sum.inl)) ∧
      Respects Q (Sum.elim (x ∘ Sum.inr) (y ∘ Sum.inr)) := by
  constructor
  · intro h
    constructor
    · rintro (a|b) (a'|b') r
      · exact h (.inl (.inl a)) (.inl (.inl a')) (congrArg Sum.inl (Quotient.sound r))
      · exact h (.inl (.inl a)) (.inr (.inl b')) (congrArg Sum.inl (Quotient.sound r))
      · exact h (.inr (.inl b)) (.inl (.inl a')) (congrArg Sum.inl (Quotient.sound r))
      · exact h (.inr (.inl b)) (.inr (.inl b')) (congrArg Sum.inl (Quotient.sound r))
    · rintro (c|d) (c'|d') r
      · exact h (.inl (.inr c)) (.inl (.inr c')) (congrArg Sum.inr (Quotient.sound r))
      · exact h (.inl (.inr c)) (.inr (.inr d')) (congrArg Sum.inr (Quotient.sound r))
      · exact h (.inr (.inr d)) (.inl (.inr c')) (congrArg Sum.inr (Quotient.sound r))
      · exact h (.inr (.inr d)) (.inr (.inr d')) (congrArg Sum.inr (Quotient.sound r))
  · rintro ⟨hp,hq⟩ i j h
    let color := Sum.elim
      (Quotient.lift (Sum.elim (x ∘ Sum.inl) (y ∘ Sum.inl)) (s := P) hp)
      (Quotient.lift (Sum.elim (x ∘ Sum.inr) (y ∘ Sum.inr)) (s := Q) hq)
    have e := congrArg color h
    rcases i with ((a|c)|(b|d)) <;> rcases j with ((a'|c')|(b'|d')) <;> exact e

theorem matrix_parallel {R : Type*} [Semiring R] (P : Setoid (A ⊕ B)) (Q : Setoid (C ⊕ D))
    (x : A ⊕ C → K) (y : B ⊕ D → K) :
    matrix K R (parallel P Q) x y =
      matrix K R P (x ∘ Sum.inl) (y ∘ Sum.inl) * matrix K R Q (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp only [matrix, respects_parallel]
  split_ifs <;> simp_all

theorem weighted_parallel (n a b : ℕ) (P : Setoid (A ⊕ B)) (Q : Setoid (C ⊕ D))
    (x : A ⊕ C → Fin n) (y : B ⊕ D → Fin n) :
    weighted n (a+b) (parallel P Q) x y =
      weighted n a P (x ∘ Sum.inl) (y ∘ Sum.inl) *
      weighted n b Q (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp only [weighted, Matrix.smul_apply, smul_eq_mul, matrix_parallel, pow_add]
  ac_rfl

theorem parallel_comp [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    (P : Setoid (A ⊕ B)) (Q : Setoid (C ⊕ D)) (S : Setoid (B ⊕ E)) (T : Setoid (D ⊕ F)) :
    loops (parallel P Q) (parallel S T) = loops P S + loops Q T ∧
      compose (parallel P Q) (parallel S T) = parallel (compose P S) (compose Q T) := by
  apply detect
  intro n
  ext x z
  have mul {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
      (p : Setoid (U ⊕ V)) (q : Setoid (V ⊕ W)) :
      weighted n (loops p q) (compose p q) = weighted n 0 p * weighted n 0 q := by
    rw [weighted_mul, zero_add, zero_add]
  rw [weighted_parallel, mul, mul, mul, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [← (Equiv.sumArrowEquivProdArrow B D (Fin n)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [weighted, pow_zero, one_smul, matrix_parallel]
  change (matrix _ _ P _ y * matrix _ _ Q _ w) * (matrix _ _ S y _ * matrix _ _ T w _) = _
  ac_rfl

end CatLib.PartitionDiagram
