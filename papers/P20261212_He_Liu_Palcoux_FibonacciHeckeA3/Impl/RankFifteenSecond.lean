/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankFifteen
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.Pointed.Rank
public import Mathlib.Data.Fin.VecNotation

/-! # Excluding the rank-fifteen dual at Hecke module rank eighteen

Proposition 10.1, case `(0,1)`. The pivot labels are `11,9,4,19,15`, in this order.
The Gram matrix, dimension formula and indicator formula are the outputs of
`central(0,1)` in He, Liu and Palcoux,
[certificates/morita_profiles.py](https://github.com/sebastienpalcoux/morita-fib-hecke-a3/blob/06791ddc0b73d60a93c07a86489a0de0fbd4b919/certificates/morita_profiles.py).

We bypass the enumeration of the four factorizations. If no column has the
form `(0,b,1,0,1)`, three quadratic inequalities lead to a contradiction.
Their sums use only the given Gram entries. The column we find has indicator
one and dimension `φ`, so the Fibonacci matching forces even rank.
-/

@[expose] public section
namespace CatLib.MoritaClassification
open Finset

/-- Residual Gram matrix of the restriction rows `11,9,4,19,15`. -/
def eighteenGram : Fin 5 → Fin 5 → ℕ :=
  ![![3,1,3,4,1], ![1,7,5,2,7], ![3,5,8,6,9], ![4,2,6,26,16], ![1,7,9,16,27]]

namespace EighteenPivots

-- The first two forms have sums 143 and 3. On a column with b = 2,
-- one of them exceeds its entire sum, depending on whether e ≤ 1 or e ≥ 2.
private def Q (a b c d e : ℤ) : ℤ :=
  55*(a*a) - 45*(a*b) - 40*(a*c) - 25*(a*d) + 20*(a*e) +
  37*(b*b) + 17*(b*d) - 19*(b*e) - 7*(c*c) + 13*(c*d) - 6*(c*e) +
  4*(d*d) - 9*(d*e) + 5*(e*e)

private def P (a b c d e : ℤ) : ℤ :=
  2*(a*b) - 2*(b*c) + 2*(b*d) + b*e

-- Once b = 2 is excluded, this form is nonnegative but its sum is -1.
private def R (a b d e : ℤ) : ℤ :=
  2*(a*b) - 2*(b*b) + 2*(b*d) + b*e

set_option maxHeartbeats 3000000 in
private theorem check_columns :
    ∀ (a : Fin 2) (b : Fin 3) (c : Fin 2) (d e : Fin 6),
      a.val * b.val ≤ 1 → b.val * d.val ≤ 2 →
      0 < a.val + d.val + e.val → b.val ≤ a.val + c.val + d.val →
      ¬ (a.val = 0 ∧ c.val = 1 ∧ d.val = 0 ∧ e.val = 1) →
      0 ≤ Q a.val b.val c.val d.val e.val ∧
      0 ≤ P a.val b.val c.val d.val e.val ∧
      (Q a.val b.val c.val d.val e.val ≤ 143 →
        P a.val b.val c.val d.val e.val ≤ 3 → 0 ≤ R a.val b.val d.val e.val) := by
  decide +kernel

set_option maxHeartbeats 900000 in
/-- Any nonzero integral columns with the displayed Gram entries,
indicator bound and row inequality include a column `(0,b,1,0,1)`. -/
theorem exists_golden_column {ι : Type*} (I : Finset ι) (m : Fin 5 → ι → ℕ)
    (gram : ∀ i j, ∑ x ∈ I, m i x * m j x = eighteenGram i j)
    (nonzero : ∀ x ∈ I, 0 < m 0 x + m 3 x + m 4 x)
    (row : ∀ x ∈ I, m 1 x ≤ m 0 x + m 2 x + m 3 x)
    (indicator : ∀ x ∈ I, m 2 x ≤ 1) :
    ∃ x ∈ I, m 0 x = 0 ∧ m 2 x = 1 ∧ m 3 x = 0 ∧ m 4 x = 1 := by
  by_contra missing
  let f (i : Fin 5) (x : ι) : ℤ := m i x
  let q (x : ι) := Q (f 0 x) (f 1 x) (f 2 x) (f 3 x) (f 4 x)
  let p (x : ι) := P (f 0 x) (f 1 x) (f 2 x) (f 3 x) (f 4 x)
  let r (x : ι) := R (f 0 x) (f 1 x) (f 3 x) (f 4 x)
  have count (i j) : ∑ x ∈ I, f i x * f j x = (eighteenGram i j : ℤ) := by
    unfold f
    exact_mod_cast gram i j
  have sums : ∑ x ∈ I, q x = 143 ∧ ∑ x ∈ I, p x = 3 ∧ ∑ x ∈ I, r x = -1 := by
    simp only [q, p, r, Q, P, R, sum_add_distrib, sum_sub_distrib, ← mul_sum, count]
    decide +kernel
  have bounds (x) (hx : x ∈ I) :
      0 ≤ q x ∧ 0 ≤ p x ∧ (q x ≤ 143 → p x ≤ 3 → 0 ≤ r x) := by
    have le (i j) : m i x * m j x ≤ eighteenGram i j :=
      (single_le_sum (f := fun y => m i y * m j y) (fun _ _ => Nat.zero_le _) hx).trans_eq
        (gram i j)
    have cap (i : Fin 5) {n : ℕ} (lt : eighteenGram i i < n*n) : m i x < n :=
      lt_of_not_ge fun h => lt.not_ge ((Nat.mul_le_mul h h).trans (le i i))
    exact check_columns ⟨m 0 x, cap 0 (by decide)⟩
      ⟨m 1 x, cap 1 (by decide)⟩ ⟨m 2 x, Nat.lt_succ_of_le (indicator x hx)⟩
      ⟨m 3 x, cap 3 (by decide)⟩ ⟨m 4 x, cap 4 (by decide)⟩
      (le 0 1) (le 1 3) (nonzero x hx) (row x hx) (fun h => missing ⟨x,hx,h⟩)
  have positive : 0 ≤ ∑ x ∈ I, r x := by
    apply sum_nonneg
    intro x hx
    exact (bounds x hx).2.2
      ((single_le_sum (f := q) (fun y hy => (bounds y hy).1) hx).trans_eq sums.1)
      ((single_le_sum (f := p) (fun y hy => (bounds y hy).2.1) hx).trans_eq sums.2.1)
  rw [sums.2.2] at positive
  omega

end EighteenPivots

noncomputable section
open CategoryTheory MonoidalCategory
open scoped goldenRatio Classical
variable {D : Type*} [Category* D] [FusionCategory ℂ D]

/-- The nonnegative coordinates of a restriction column. -/
def pivotEntry (X : Fin 5 → D) (x : SimpleClass D) (i : Fin 5) : ℕ :=
  Module.finrank ℂ (x.rep ⟶ X i)

/-- Inputs from the central restriction calculation for the candidate
of Hecke rank eighteen. `X` consists of the five restricted pivot objects.
The row inequality comes from row 3 of the change of coordinates. -/
structure EighteenPivots (D : Type*) [Category* D] [FusionCategory ℂ D] where
  p : PivotalStructure D
  X : Fin 5 → D
  gram : ∀ i j, nonunitHomRank (X i) (X j) = eighteenGram i j
  row : ∀ x, x ≠ fusionUnitClass ℂ →
    pivotEntry X x 1 ≤ pivotEntry X x 0 + pivotEntry X x 2 + pivotEntry X x 3
  ind : ∀ x, x ≠ fusionUnitClass ℂ → secondIndicator p x.rep = (pivotEntry X x 2 : ℂ)
  dim : ∀ x, x ≠ fusionUnitClass ℂ →
    let m := pivotEntry X x
    fusionFPDim ℂ x.rep + m 2 = 2 * (m 0 : ℝ) + m 3 + m 4 +
      (m 0 + 2 * (m 3 : ℝ) + m 4) * φ

namespace EighteenPivots

variable (q : EighteenPivots D)

private theorem indicator (x : SimpleClass D) (hx : x ≠ fusionUnitClass ℂ) :
    pivotEntry q.X x 2 ≤ 1 := by
  have sign := secondIndicator_simple q.p x.rep
  rw [q.ind x hx] at sign
  rcases sign with h | h | h <;>
    have := congrArg Complex.re h <;> simp at this <;> norm_cast at this <;> omega

private theorem support (x : SimpleClass D) (hx : x ≠ fusionUnitClass ℂ) :
    0 < pivotEntry q.X x 0 + pivotEntry q.X x 3 + pivotEntry q.X x 4 := by
  by_contra! h
  have zero (i : Fin 5) (hi : i = 0 ∨ i = 3 ∨ i = 4) : pivotEntry q.X x i = 0 := by
    rcases hi with rfl | rfl | rfl <;> omega
  have eq := q.dim x hx
  simp [zero 0 (by decide), zero 3 (by decide), zero 4 (by decide)] at eq
  linarith [fusionFPDim_rep_pos ℂ x, Nat.cast_nonneg (α := ℝ) (pivotEntry q.X x 2)]

include q in
/-- Every nonunit simple has dimension at least `φ`, by the column formula
and the bound of one on its indicator. -/
theorem dim_lower (x : SimpleClass D) (hx : x ≠ fusionUnitClass ℂ) :
    φ ≤ fusionFPDim ℂ x.rep := by
  let m := pivotEntry q.X x
  have bound : m 2 ≤ 1 := q.indicator x hx
  have pos : 0 < m 0 + m 3 + m 4 := q.support x hx
  have const : (m 2 : ℝ) ≤ 2 * (m 0 : ℝ) + m 3 + m 4 := by
    exact_mod_cast (show m 2 ≤ 2 * m 0 + m 3 + m 4 by omega)
  have coeff : (1 : ℝ) ≤ (m 0 : ℝ) + 2 * m 3 + m 4 := by
    exact_mod_cast (show 1 ≤ m 0 + 2 * m 3 + m 4 by omega)
  have eq : fusionFPDim ℂ x.rep + m 2 = 2 * (m 0 : ℝ) + m 3 + m 4 +
      (m 0 + 2 * (m 3 : ℝ) + m 4) * φ := q.dim x hx
  linarith [mul_le_mul_of_nonneg_right coeff Real.goldenRatio_pos.le]

include q in
/-- The column forced by the residual Gram equations has dimension `φ`
and nonzero indicator, hence is self-dual. -/
theorem exists_golden [Fintype (SimpleClass D)] :
    ∃ i : SimpleClass D, Nonempty (i.repᘁ ≅ i.rep) ∧ fusionFPDim ℂ i.rep = φ := by
  let I := univ.erase (fusionUnitClass (C := D) ℂ)
  let m (i : Fin 5) (x : SimpleClass D) := pivotEntry q.X x i
  have gram (i j) : ∑ x ∈ I, m i x * m j x = eighteenGram i j :=
    (nonunitHomRank_eq (q.X i) (q.X j)).symm.trans (q.gram i j)
  obtain ⟨x,hx,ha,hc,hd,he⟩ := exists_golden_column I m gram
    (fun x hx => q.support x (ne_of_mem_erase hx))
    (fun x hx => q.row x (ne_of_mem_erase hx))
    (fun x hx => q.indicator x (ne_of_mem_erase hx))
  unfold m at ha hc hd he
  have ne := ne_of_mem_erase hx
  refine ⟨x, ?_, ?_⟩
  · by_contra h
    have sign := secondIndicator_of_not_selfDual q.p x.rep (fun hh => h (hh.map Iso.symm))
    simp [q.ind x ne, hc] at sign
  · have eq := q.dim x ne
    simp [ha, hc, hd, he] at eq
    linarith

include q in
/-- Proposition 10.1, case `(0,1)`. The forced Fibonacci object acts by
a matching on all the simples, contradicting dual rank fifteen. -/
theorem even_rank [Fintype (SimpleClass D)] : Even (Fintype.card (SimpleClass D)) := by
  obtain ⟨i, ⟨sd⟩, dim⟩ := q.exists_golden
  apply even_rank_of_goldenRatio ℂ sd dim
  intro j invertible
  by_contra ne
  have lower := q.dim_lower j ne
  rw [fusionFPDim_rep_of_invertible ℂ j invertible] at lower
  exact Real.one_lt_goldenRatio.not_ge lower

end EighteenPivots
end

end CatLib.MoritaClassification
