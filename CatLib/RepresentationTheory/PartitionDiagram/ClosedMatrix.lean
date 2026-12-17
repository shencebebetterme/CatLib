/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:55:57 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Triangles
public import CatLib.RepresentationTheory.PartitionDiagram.Closure

/-! # Closing a diagram at a nonnegative integer

Contracting a matrix against a cup and cap forces the two legs to have
the same colors. In particular this computes the usual matrix trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical
variable {A : Type} [Fintype A] (k : Type) [Field k] (n : ℕ)

private theorem sum_diag (f : (A ⊕ A → Fin n) → k) :
    ∑ z : A ⊕ A → Fin n, (if z ∘ Sum.inl = z ∘ Sum.inr then 1 else 0) * f z =
      ∑ x : A → Fin n, f (Sum.elim x x) := by
  rw [← (Equiv.sumArrowEquivProdArrow A A (Fin n)).symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y, (if x = y then 1 else 0) * f (Sum.elim x y)) = _
  simp

theorem matrix_close (P : Setoid (A ⊕ A)) (u v : Empty → Fin n) :
    (matrix (Fin n) k (cup A) * (matrix (Fin n) k (parallel P (graph (Equiv.refl A))) *
      matrix (Fin n) k (cap A))) u v = (matrix (Fin n) k P).trace := by
  have e (x : A ⊕ A → Fin n) : matrix (Fin n) k (cup A) u x =
      if x ∘ Sum.inl = x ∘ Sum.inr then 1 else 0 := by simp only [matrix,respects_cup]
  have l (x : A ⊕ A → Fin n) : matrix (Fin n) k (cap A) x v =
      if x ∘ Sum.inl = x ∘ Sum.inr then 1 else 0 := by simp only [matrix,respects_cap]
  rw [Matrix.mul_apply]
  simp only [e]
  rw [sum_diag,Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.mul_apply,Matrix.diag_apply]
  simp only [l,mul_comm _ (ite _ (1:k) 0)]
  rw [sum_diag]
  have h (y : A → Fin n) :
      matrix (Fin n) k (parallel P (graph (Equiv.refl A))) (Sum.elim x x) (Sum.elim y y) =
        matrix (Fin n) k P x y * (if x = y then 1 else 0) := by
    rw [matrix_parallel,matrix_graph]
    congr 2
  simp [h]

end CatLib.PartitionDiagram
