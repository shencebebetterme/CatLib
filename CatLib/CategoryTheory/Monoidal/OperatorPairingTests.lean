/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:37:59 +08:00
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite tests for scalar contractions

Eliminate one pivot at a time, clearing its denominator. A bound on
triangular families guarantees that this process stops. The argument
does not require a vector space structure over the residue field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace PairingTests

variable {X Y : Type*} {k K : Type*} [Field k] [Field K] [Algebra k K]
  (p : X → Y → K)

/-- No triangular list of nonzero pivots on the admissible rows
can have length greater than d. -/
def Bound (P : X → Prop) (d : ℕ) : Prop :=
  ∀ n (x : Fin n → X) (y : Fin n → Y), (∀ i, P (x i)) →
    (∀ i j, j < i → p (x i) (y j) = 0) → (∀ i, p (x i) (y i) ≠ 0) → n ≤ d

/-- Finite data controlling membership of the pairing in subalgebras. -/
structure Tests (k : Type*) [Field k] [Algebra k K] (P : X → Prop) where
  rows : Finset X
  cols : Finset Y
  coeff : Finset K
  mem (B : Subalgebra k K) (inc : ∀ c ∈ coeff, c ∈ B) (x : X) (y : Y)
    (hx : P x) (r : ∀ a ∈ rows, p a y ∈ B) (c : ∀ b ∈ cols, p x b ∈ B) : p x y ∈ B

private theorem bound_succ {P : X → Prop} {d : ℕ} (bd : Bound p P (d+1))
    {a : X} {b : Y} (ha : P a) (nz : p a b ≠ 0) :
    Bound p (fun x => P x ∧ p x b = 0) d := by
  intro n x y hx lower diag
  apply Nat.le_of_succ_le_succ
  refine bd _ (Fin.cons a x) (Fin.cons b y) (Fin.cases ha fun i => (hx i).1) ?_
    (Fin.cases nz fun i => diag i)
  intro i j h
  cases i using Fin.cases with
  | zero => exact (Fin.not_lt_zero j h).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (hx i).2
    | succ j => exact lower i j (Fin.succ_lt_succ_iff.mp h)

variable (k) in
/-- Fraction-free elimination reduces all pairings to a finite family
of rows and columns. Only finitely many inverse pivot values are used. -/
theorem exists_tests (d : ℕ) (P : X → Prop) (bd : Bound p P d)
    (elim : ∀ a x, P a → P x → ∀ b, ∃ z, P z ∧
      ∀ y, p z y = p a b * p x y - p x b * p a y) : Nonempty (Tests p k P) := by
  induction d generalizing P with
  | zero =>
    refine ⟨⟨∅, ∅, ∅, fun B _ x y hx _ _ => ?_⟩⟩
    by_cases h : p x y = 0
    · rw [h]; exact B.zero_mem
    · have le := bd 1 (fun _ => x) (fun _ => y) (fun _ => hx)
        (fun i j e => by omega) (fun _ => h)
      omega
  | succ d ih =>
    by_cases pivot : ∃ a b, P a ∧ p a b ≠ 0
    · obtain ⟨a,b,ha,nz⟩ := pivot
      obtain ⟨T⟩ := ih _ (bound_succ p bd ha nz) (by
        intro q x hq hx c
        obtain ⟨z,hz,e⟩ := elim q x hq.1 hx.1 c
        exact ⟨z,⟨hz,by rw [e, hq.2, hx.2, mul_zero, mul_zero, sub_zero]⟩,e⟩)
      refine ⟨⟨insert a T.rows, insert b T.cols,
        insert (p a b)⁻¹ (insert (p a b) (T.coeff ∪ T.cols.image (p a))), ?_⟩⟩
      intro B h x y hx r c
      obtain ⟨z,hz,e⟩ := elim a x ha hx b
      have hxb := c b (Finset.mem_insert_self _ _)
      have hay := r a (Finset.mem_insert_self _ _)
      have hzy : p z y ∈ B := by
        refine T.mem B (fun u hu => h u (by simp [hu])) z y
          ⟨hz,by rw [e, mul_comm, sub_self]⟩ (fun u hu => r u (by simp [hu])) ?_
        intro v hv
        rw [e]
        exact B.sub_mem (B.mul_mem (h _ (by simp)) (c _ (by simp [hv])))
          (B.mul_mem hxb (h _ (by
            simp only [Finset.mem_insert, Finset.mem_union]
            exact Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ hv))))))
      have eq : p x y = (p a b)⁻¹ * (p z y + p x b * p a y) := by
        rw [e, sub_add_cancel, inv_mul_cancel_left₀ nz]
      rw [eq]
      exact B.mul_mem (h _ (by simp)) (B.add_mem hzy (B.mul_mem hxb hay))
    · push Not at pivot
      refine ⟨⟨∅,∅,∅,fun B _ x y hx _ _ => ?_⟩⟩
      rw [pivot x y hx]
      exact B.zero_mem

end PairingTests
end CatLib
