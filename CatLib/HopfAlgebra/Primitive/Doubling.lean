/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:53:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Primitive.Filtration

/-! # Doubling on the associated graded algebra

The diagonal specialization of EGNO's polynomial identity P(x + y) = P(x) + P(y)
acts on degree n by 2^n. In a noncommutative enveloping algebra we track the
lower-degree commutators explicitly. This computes the leading term without
choosing an ordering of the basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Primitive
open Coalgebra Bialgebra
open scoped TensorProduct

variable {k A : Type*} [Field k] [Ring A] [Bialgebra k A]

/-- Insert a between the two components of the coproduct and multiply.
For a = 1 this is multiplication after comultiplication. -/
def insert (k : Type*) [Field k] {A : Type*} [Ring A] [Bialgebra k A] (a : A) : A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (LinearMap.mulRight k a).rTensor A ∘ₗ comul

@[simp] theorem insert_one (a : A) : insert k a 1 = a := by
  simp [insert, Algebra.TensorProduct.one_def]

theorem insert_primitive {x : A} (hx : IsPrimitiveElem k x) :
    insert k 1 x = (2 : k) • x := by
  simp [insert, hx.comul_eq_tmul_add_tmul, two_smul]

/-- A primitive letter at the end of a word can enter either tensor factor. -/
theorem insert_mul_primitive (a x : A) {y : A} (hy : IsPrimitiveElem k y) :
    insert k a (x * y) = insert k (y * a) x + insert k a x * y := by
  simp only [insert, LinearMap.comp_apply, Bialgebra.comul_mul, hy.comul_eq_tmul_add_tmul]
  induction comul (R := k) x using TensorProduct.inductionOn with
  | add _ _ hu hv =>
    simp only [add_mul, map_add, hu, hv]
    abel
  | tmul b c =>
    simp [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, add_comm]

variable {L : Submodule k A}

/-- Replacing y * a + a * y by twice y * a only changes lower degrees. -/
private theorem commute_leading (hc : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    {n m : ℕ} {x y a : A} (hx : x ∈ words L n) (hy : y ∈ L) (ha : a ∈ words L m) :
    (2 : k) ^ n • (x * (y * a + a * y)) - (2 : k) ^ (n + 1) • (x * y * a) ∈
      words L (n + m) := by
  have h := (words L (n + m)).smul_mem ((2 : k) ^ n)
    (mul_mem_words hx (commutator_mem_words hc hy ha))
  rw [pow_succ, mul_smul, two_smul, ← smul_sub, mul_assoc, mul_add,
    add_sub_add_left_eq_sub, ← mul_sub]
  exact h

/-- μΔ has leading coefficient 2^n. We retain an arbitrary inserted word
in the induction because the two factors in Δ need not commute. -/
theorem insert_leading (hp : ∀ x ∈ L, IsPrimitiveElem k x)
    (hc : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    {n m : ℕ} {x a : A} (hx : x ∈ words L n) (ha : a ∈ words L m) :
    insert k a x - (2 : k) ^ n • (x * a) ∈ words L (n + m - 1) := by
  induction n generalizing m x a with
  | zero =>
    rw [words_zero, Submodule.mem_one] at hx
    obtain ⟨r, rfl⟩ := hx
    simp [Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    rw [show n + 1 + m - 1 = n + m by omega]
    rw [words_succ] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, add_mul, smul_add, add_sub_add_comm]
    refine Submodule.add_mem _ ?_ ?_
    · have h := words_mono L (Nat.sub_le (n + m) 1) (ih hu ha)
      have h' := mul_mem_words hu ha
      have hu' := Submodule.add_mem _ h (Submodule.smul_mem _ ((2 : k) ^ n) h')
      rw [sub_add_cancel] at hu'
      exact Submodule.sub_mem _ hu' (Submodule.smul_mem _ _ h')
    · refine Submodule.mul_induction_on
        (C := fun w => insert k a w - (2 : k) ^ (n + 1) • (w * a) ∈ words L (n + m)) hv ?_ ?_
      · intro b hb y hy
        have hy' := mem_words_one hy
        have h := ih hb (mul_mem_words hy' ha)
        rw [show n + (1 + m) - 1 = n + m by omega] at h
        have h' : (insert k a b - (2 : k) ^ n • (b * a)) * y ∈ words L (n + m) := by
          cases n with
          | zero =>
            rw [words_zero, Submodule.mem_one] at hb
            obtain ⟨r, rfl⟩ := hb
            simp [Algebra.algebraMap_eq_smul_one]
          | succ n =>
            have t := mul_mem_words (ih hb ha) hy'
            rwa [show n + 1 + m - 1 + 1 = n + 1 + m by omega] at t
        have hsum := Submodule.add_mem _ h h'
        rw [sub_mul, smul_mul_assoc, sub_add_sub_comm, ← smul_add, mul_assoc b a y,
          ← mul_add] at hsum
        rw [insert_mul_primitive a b (hp y hy)]
        have t := Submodule.add_mem _ hsum (commute_leading hc hb hy ha)
        rwa [sub_add_sub_cancel] at t
      · intro _ _ h h'
        rw [map_add, add_mul, smul_add, add_sub_add_comm]
        exact Submodule.add_mem _ h h'

end CatLib.Primitive
