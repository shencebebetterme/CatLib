/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 11:10:00 +08:00
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.Real.GoldenRatio

/-! # Matching decomposition of a Fibonacci action

A symmetric integral action of the based ring with relation `x² = 1 + x`
pairs the simple labels. The diagonal picks the higher endpoint of each
pair. This is the graph argument in sections 2, 3 and 6 of *The Morita class of
the Fibonacci Hecke category of type A3*.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped goldenRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonnegative symmetric integral operator with `A² = I + A`. -/
structure IsFibonacciAction (A : Matrix ι ι ℤ) : Prop where
  nonneg (i j : ι) : 0 ≤ A i j
  symm (i j : ι) : A i j = A j i
  quadratic : A * A = 1 + A

namespace IsFibonacciAction
variable {A : Matrix ι ι ℤ} (h : IsFibonacciAction A)

include h

private theorem row_sq (i : ι) :
    A i i * A i i + ∑ j ∈ Finset.univ.erase i, A i j ^ 2 = 1 + A i i := by
  have eq := congrArg (fun B : Matrix ι ι ℤ => B i i) h.quadratic
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply_eq] at eq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at eq
  refine Eq.trans ?_ eq
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [h.symm j i, sq]

/-- A vertex has at most one loop. -/
theorem diag (i : ι) : A i i = 0 ∨ A i i = 1 := by
  have b : 0 ≤ ∑ j ∈ Finset.univ.erase i, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d := h.nonneg i i
  have s := h.row_sq i
  by_contra! ne
  have two : 2 ≤ A i i := by omega
  nlinarith

/-- Exactly one off-diagonal entry is `1`, and all others vanish. -/
theorem row (i : ι) :
    ∃ j, j ≠ i ∧ A i j = 1 ∧ ∀ k, k ≠ i → k ≠ j → A i k = 0 := by
  have eq : ∑ j ∈ Finset.univ.erase i, A i j ^ 2 = 1 := by
    have hs := h.row_sq i
    rcases h.diag i with d | d <;> rw [d] at hs <;> omega
  obtain ⟨j,hj,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [eq]; decide :
    ∑ j ∈ Finset.univ.erase i, A i j ^ 2 ≠ 0)
  have hj1 : A i j = 1 := by
    have b := Finset.single_le_sum (f := fun k => A i k ^ 2) (fun k _ => sq_nonneg _) hj
    have nz : A i j ≠ 0 := fun e => hp (by simp [e])
    have pos := h.nonneg i j
    have : 1 ≤ A i j := by omega
    nlinarith
  refine ⟨j,(Finset.mem_erase.mp hj).1,hj1,fun k ki kj => ?_⟩
  rw [← Finset.add_sum_erase _ _ hj, hj1, one_pow, add_eq_left] at eq
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp eq k
    (Finset.mem_erase.mpr ⟨kj,Finset.mem_erase.mpr ⟨ki,Finset.mem_univ _⟩⟩)
  exact sq_eq_zero_iff.mp z

/-- The unique neighbor other than the vertex itself. -/
def partner (i : ι) : ι := (h.row i).choose

theorem partner_ne (i : ι) : h.partner i ≠ i := (h.row i).choose_spec.1

theorem edge (i : ι) : A i (h.partner i) = 1 := (h.row i).choose_spec.2.1

theorem zero {i j : ι} (ji : j ≠ i) (jp : j ≠ h.partner i) : A i j = 0 :=
  (h.row i).choose_spec.2.2 _ ji jp

/-- The partner map is a fixed-point-free involution. -/
theorem involutive : Function.Involutive h.partner := by
  intro i
  by_contra ne
  have z := h.zero (h.partner_ne i).symm (Ne.symm ne)
  rw [h.symm, h.edge] at z
  contradiction

/-- The matching splits each row sum into the loop and edge terms. -/
theorem sum_row {R : Type*} [Ring R] (i : ι) (d : ι → R) :
    ∑ j, (A i j : R) * d j = (A i i : R) * d i + d (h.partner i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem (h.partner i)
      (Finset.mem_erase.mpr ⟨h.partner_ne i, Finset.mem_univ _⟩), h.edge]
  · simp
  · exact fun j hj ne => by simp [h.zero (Finset.mem_erase.mp hj).1 ne]

/-- Exactly one endpoint of every matching edge carries a loop. -/
theorem one_loop (i : ι) : A i i + A (h.partner i) (h.partner i) = 1 := by
  have eq := congrArg (fun B : Matrix ι ι ℤ => B i (h.partner i)) h.quadratic
  have r := h.sum_row i (fun j => A j (h.partner i))
  simp only [Int.cast_id, h.edge, mul_one] at r
  simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply_ne (h.partner_ne i).symm,
    r, h.edge, zero_add] using eq

/-- Summing the loop count gives twice the trace, so the rank is even. -/
theorem even_card : Even (Fintype.card ι) := by
  rw [← Int.even_coe_nat]
  refine ⟨∑ i, A i i, ?_⟩
  let p : ι ≃ ι := ⟨h.partner, h.partner, h.involutive, h.involutive⟩
  have e : ∑ i, A (h.partner i) (h.partner i) = ∑ i, A i i := p.sum_comp (fun i => A i i)
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h.one_loop i)
  simpa only [Finset.sum_add_distrib, e, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using t.symm

/-- If `d` is an eigenvector of eigenvalue `φ`, every unlooped vertex
of weight `e` is paired with a looped vertex of weight `φ * e`. -/
theorem partner_weight {d : ι → ℝ}
    (hd : ∀ i, ∑ j, (A i j : ℝ) * d j = φ * d i)
    {i : ι} (hi : A i i = 0) : d (h.partner i) = φ * d i := by
  simpa only [h.sum_row, hi, Int.cast_zero, zero_mul, zero_add] using hd i

/-- For a positive dimension vector, a vertex of least weight has no loop. -/
theorem diag_of_le {d : ι → ℝ} (pos : ∀ i, 0 < d i)
    (hd : ∀ i, ∑ j, (A i j : ℝ) * d j = φ * d i)
    {i : ι} (le : d i ≤ d (h.partner i)) : A i i = 0 := by
  refine (h.diag i).resolve_right (fun lo => ?_)
  have e := hd i
  rw [h.sum_row, lo, Int.cast_one, one_mul] at e
  linarith [mul_lt_mul_of_pos_right Real.goldenRatio_lt_two (pos i)]

end IsFibonacciAction
end CatLib
