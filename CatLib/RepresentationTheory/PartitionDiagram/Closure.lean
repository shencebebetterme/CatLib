/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:04:14 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Evaluation
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The trace of a closed partition diagram

An exact pattern with b blocks occurs on n colors in n(n−1)⋯(n−b+1)
ways. This polynomial gives the trace functional at any parameter and
identifies its natural-number values with ordinary matrix traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical
open Polynomial

variable {k : Type*} [Field k] {U : Type} [Fintype U]

/-- Colorings with a prescribed kernel amount to injections of the blocks. -/
def exactColorings (P : Setoid U) (n : ℕ) :
    {x : U → Fin n // Setoid.ker x = P} ≃ (Quotient P ↪ Fin n) where
  toFun x :=
    { toFun := Quotient.lift x.val (s := P) (by
        intro a b h
        rw [← x.property] at h
        exact h)
      inj' := by
        intro a b
        induction a, b using Quotient.inductionOn₂ with
        | _ a b =>
          intro e
          apply Quotient.sound
          rw [← x.property]
          exact e }
  invFun f := ⟨f ∘ Quotient.mk P, Setoid.ext fun _ _ => f.injective.eq_iff.trans Quotient.eq⟩
  left_inv x := rfl
  right_inv f := by
    ext a
    induction a using Quotient.inductionOn
    rfl

/-- The size polynomial of an equality pattern. -/
def weight (k : Type*) [Field k] (P : Setoid U) : k[X] :=
  descPochhammer k (Nat.card (Quotient P))

omit [Fintype U] in
theorem weight_ne_zero (t : k) (ht : ∀ n : ℕ, t ≠ (n:k)) (P : Setoid U) :
    (weight k P).eval t ≠ 0 := by
  rw [weight, descPochhammer_eval_eq_prod_range]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht i)

theorem sum_patterns [DecidableEq U] [Fintype (Setoid U)] (n : ℕ) (f : Setoid U → k) :
    ∑ x : U → Fin n, f (Setoid.ker x) =
      ∑ P, f P * (weight k P).eval (n : k) := by
  rw [← Fintype.sum_fiberwise' (fun x : U → Fin n => Setoid.ker x) f]
  apply Finset.sum_congr rfl
  intro P _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr (exactColorings P n),
    Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul, weight,
    descPochhammer_eval_eq_descFactorial, Nat.card_eq_fintype_card, mul_comm]

variable {A B : Type} [Fintype A] [Fintype B]

/-- Close the two rows by joining corresponding vertices. -/
def close (t : k) : Diagrams k A A →ₗ[k] k :=
  letI := Fintype.ofFinite (Setoid A)
  ∑ P : Setoid A, (weight k P).eval t •
    ((LinearMap.proj (P.comap (Sum.elim id id))) ∘ₗ pattern k (A ⊕ A))

theorem close_apply (t : k) (f : Diagrams k A A) :
    letI := Fintype.ofFinite (Setoid A)
    close t f = ∑ P : Setoid A, pattern k _ f (P.comap (Sum.elim id id)) *
      (weight k P).eval t := by
  simp only [close, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, smul_eq_mul, mul_comm]

theorem close_nat (n : ℕ) (f : Diagrams k A A) :
    close (n:k) f = (evaluate k n f).trace := by
  let := Fintype.ofFinite (Setoid A)
  rw [close_apply, ← sum_patterns n (fun P : Setoid A => pattern k _ f (P.comap (Sum.elim id id))),
    Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, evaluate_apply]
  have e : (Setoid.ker x).comap (Sum.elim id id) = Setoid.ker (Sum.elim x x) := by
    apply Setoid.ext
    rintro (a|a) (b|b) <;> rfl
  rw [e]

omit [Fintype B] in
theorem polynomial_close (f : Diagrams k A B) (g : Diagrams k B A) :
    ∃ p : k[X], ∀ t : k, close t (glue t f g) = p.eval t := by
  let := Fintype.ofFinite (Setoid A)
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, fun t => by simp⟩
  | add _ _ i j =>
    obtain ⟨p,h⟩ := i
    obtain ⟨q,l⟩ := j
    exact ⟨p+q, fun t => by rw [map_add, LinearMap.add_apply, map_add, h, l, eval_add]⟩
  | single P a =>
    induction g using Finsupp.induction_linear with
    | zero => exact ⟨0, fun t => by simp⟩
    | add _ _ i j =>
      obtain ⟨p,h⟩ := i
      obtain ⟨q,l⟩ := j
      exact ⟨p+q, fun t => by rw [map_add, map_add, h, l, eval_add]⟩
    | single Q b =>
      refine ⟨∑ S : Setoid A,
        (C (a*b) * X ^ loops P Q) *
          C (if compose P Q ≤ S.comap (Sum.elim id id) then 1 else 0) * weight k S, ?_⟩
      intro t
      rw [glue_single, close_apply, eval_finsetSum]
      simp only [pattern, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul,
        eval_mul, eval_C, eval_pow, eval_X]

end CatLib.PartitionDiagram
