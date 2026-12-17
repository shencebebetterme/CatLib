/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:05:36 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Closure

/-! # Nondegeneracy of the trace pairing away from the natural numbers

Reversing an exact orbit and closing extracts its coefficient times its
size polynomial. Prove this first at every natural number, by counting
colorings, then use polynomial interpolation. In particular the pairing
separates morphisms at every parameter outside the nonnegative integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical
open Polynomial

variable {k : Type*} [Field k] {A B : Type} [Fintype A] [Fintype B]

/-- A test for an exact pattern, with its two boundaries exchanged. -/
def probe (k : Type*) [Field k] (P : Setoid (A ⊕ B)) : Diagrams k B A :=
  orbit k (P.comap Sum.swap)

omit [Fintype A] [Fintype B] in
theorem swap_ker (P : Setoid (A ⊕ B)) {n : ℕ} (x : A → Fin n) (y : B → Fin n) :
    Setoid.ker (Sum.elim y x) = P.comap Sum.swap ↔ Setoid.ker (Sum.elim x y) = P := by
  constructor
  · intro h
    apply Setoid.ext
    intro i j
    have e := congrArg (fun S : Setoid (B ⊕ A) => S.r i.swap j.swap) h
    cases i <;> cases j <;> exact e.to_iff
  · rintro rfl
    apply Setoid.ext
    rintro (i|i) (j|j) <;> rfl

theorem close_probe_nat (n : ℕ) (f : Diagrams k A B) (P : Setoid (A ⊕ B)) :
    close (n:k) (glue (n:k) f (probe k P)) =
      pattern k _ f P * (weight k P).eval (n:k) := by
  let := Fintype.ofFinite (Setoid (A ⊕ B))
  let F (Q : Setoid (A ⊕ B)) := if Q = P then pattern k _ f Q else 0
  have eq : (evaluate k n f * evaluate k n (probe k P)).trace =
      ∑ x : A ⊕ B → Fin n, F (Setoid.ker x) := by
    rw [← (Equiv.sumArrowEquivProdArrow A B (Fin n)).symm.sum_comp, Fintype.sum_prod_type,
      Matrix.trace]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro y _
    rw [evaluate_apply, evaluate_apply, probe, pattern_orbit, Pi.single_apply, swap_ker]
    change _ = F (Setoid.ker (Sum.elim x y))
    simp only [F, mul_ite, mul_one, mul_zero]
  rw [close_nat, evaluate_glue, eq]
  refine (sum_patterns n F).trans ?_
  simp [F]

variable [CharZero k]

private theorem eval_ext {p q : k[X]} (h : ∀ n : ℕ, p.eval (n:k) = q.eval (n:k)) : p = q := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono ?_
  rintro _ ⟨n,rfl⟩
  exact h n

theorem close_probe (t : k) (f : Diagrams k A B) (P : Setoid (A ⊕ B)) :
    close t (glue t f (probe k P)) = pattern k _ f P * (weight k P).eval t := by
  obtain ⟨p,h⟩ := polynomial_close f (probe k P)
  have eq : p = C (pattern k _ f P) * weight k P := by
    apply eval_ext
    intro n
    rw [← h, close_probe_nat, eval_mul, eval_C]
  rw [h, eq, eval_mul, eval_C]

theorem close_cyclic (t : k) (f : Diagrams k A B) (g : Diagrams k B A) :
    close t (glue t f g) = close t (glue t g f) := by
  obtain ⟨p,h⟩ := polynomial_close f g
  obtain ⟨q,l⟩ := polynomial_close g f
  have eq : p = q := by
    apply eval_ext
    intro n
    rw [← h, ← l, close_nat, close_nat, evaluate_glue, evaluate_glue, Matrix.trace_mul_comm]
  rw [h, l, eq]

theorem close_nondegenerate (t : k) (ht : ∀ n : ℕ, t ≠ (n:k)) (f : Diagrams k A B)
    (h : ∀ g : Diagrams k B A, close t (glue t f g) = 0) : f = 0 := by
  apply pattern_injective k _
  rw [map_zero]
  funext P
  have z := h (probe k P)
  rw [close_probe] at z
  exact (mul_eq_zero.mp z).resolve_right (weight_ne_zero t ht P)

end CatLib.PartitionDiagram
