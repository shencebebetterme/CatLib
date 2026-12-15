module

public import papers.MoritaClassification.Actions.Catalog
public import papers.MoritaClassification.Actions.Words
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # The rank calculation of Theorem 9.1

The matrix of morphism dimensions between the 24 free modules has a
factorization over the integers with a left-invertible factor of width 10.
Any other integral factorization with no zero columns has the same width.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions.RankTen

open Matrix

/-- If `F Fᵀ = H Hᵀ`, `H` has an integral left inverse and `F` has no zero columns,
the two integral matrices have the same number of columns. The point is that
the diagonal of an integral orthogonal projection consists of zeros and ones. -/
theorem card_of_gram {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq κ] (F : Matrix ι ν ℤ) (H : Matrix ι κ ℤ) (R : Matrix κ ι ℤ)
    (gram : F * Fᵀ = H * Hᵀ) (left : R * H = 1) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    Fintype.card ν = Fintype.card κ := by
  classical
  let E := R * F
  have orth : E * Eᵀ = 1 := by
    calc
      _ = R * (F * Fᵀ) * Rᵀ := by simp only [E, transpose_mul, Matrix.mul_assoc]
      _ = (R * H) * (R * H)ᵀ := by rw [gram]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [left, transpose_one, Matrix.one_mul]
  have factor : H * E = F := by
    let D := H * R - 1
    have zero : D * H = 0 := by simp [D, Matrix.sub_mul, Matrix.mul_assoc, left]
    have eq : D * F * (D * F)ᵀ = 0 := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D F, gram,
        ← Matrix.mul_assoc D H, zero, Matrix.zero_mul, Matrix.zero_mul]
    have z : D * F = 0 := by
      ext i j
      exact congr_fun (dotProduct_self_eq_zero.mp
        (show (D * F) i ⬝ᵥ (D * F) i = 0 from congrArg (fun M => M i i) eq)) j
    simpa [D, Matrix.sub_mul, Matrix.mul_assoc, E, sub_eq_zero] using z
  let P := Eᵀ * E
  have symm : Pᵀ = P := by simp [P]
  have idem : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Eᵀ E, orth, Matrix.mul_one]
  have fp : F * P = F := by
    rw [← factor, Matrix.mul_assoc]
    unfold P
    rw [← Matrix.mul_assoc E Eᵀ, orth, Matrix.one_mul]
  have diag (j : ν) : P j j = 1 := by
    have h : P j ⬝ᵥ P j = P j j := by
      change (P * Pᵀ) j j = _
      rw [symm, idem]
    have ne : P j j ≠ 0 := by
      intro hz
      have z := dotProduct_self_eq_zero.mp (h.trans hz)
      obtain ⟨i, hi⟩ := dom j
      apply hi
      calc
        F i j = (F * Pᵀ) i j := by rw [symm, fp]
        _ = 0 := by change F i ⬝ᵥ P j = 0; rw [z, dotProduct_zero]
    have le : P j j * P j j ≤ P j j :=
      (Finset.single_le_sum (f := fun k => P j k * P j k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq h
    have pos : 0 < P j j := lt_of_le_of_ne ((mul_self_nonneg _).trans le) ne.symm
    exact le_antisymm ((mul_le_mul_iff_right₀ pos).mp (by simpa using le)) (by omega)
  have trace_eq : P.trace = (Fintype.card κ : ℤ) := by
    rw [show P = Eᵀ * E from rfl, trace_mul_comm, orth, trace_one]
  simpa [Matrix.trace, diag] using trace_eq

/-- The free-module Gram matrix, computed in the regular action by counting
paths for `Yᵥ* Yw` ending at the unit, `P = [2132]` or `Q = [12321]`. -/
def gram : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of fun v w =>
  let u := (word v).reverse ++ word w
  (rank24.paths u 0 0 : ℤ) + rank24.paths u 0 18 + rank24.paths u 0 21

/-- Multiplicities in the rank-ten model, with the minimum at vertex zero. -/
def incidence : Matrix (Fin 24) (Fin 10) ℤ := Matrix.of fun v i =>
  (rank10.paths (word v) i 0 : ℤ)

/-- Choose nine simple free modules and take the difference `L₁₂₃ − L₂₃`
for the last basis vector. Rows are ordered by the vertices of `rank10`. -/
def extraction : Matrix (Fin 10) (Fin 24) ℤ := Matrix.of fun i j =>
  let f : Fin 10 → Fin 24 := ![0,1,2,3,6,5,4,7,9,10]
  (if f i = j then 1 else 0) - if i = 9 ∧ j = 7 then 1 else 0

private def rowEq (v w : Fin 24) : Prop :=
  gram v w = ((List.finRange 10).map fun j => incidence v j * incidenceᵀ j w).sum

private instance (v w : Fin 24) : Decidable (rowEq v w) := by unfold rowEq; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem gram_factor : gram = incidence * incidenceᵀ := by
  ext v w
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  have cert : ∀ v w, rowEq v w := by decide +kernel
  exact cert v w

set_option maxRecDepth 4096 in
theorem extraction_left : extraction * incidence = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_def]
  revert i j
  decide +kernel

/-- The rank in Theorem 9.1 follows for any dominant collection of free
modules with these Hom dimensions. -/
theorem card_eq_ten {ι : Type*} [Fintype ι] (F : Matrix (Fin 24) ι ℤ)
    (h : F * Fᵀ = gram) (dom : ∀ j, ∃ i, F i j ≠ 0) : Fintype.card ι = 10 :=
  (card_of_gram F incidence extraction (h.trans gram_factor) extraction_left dom).trans
    (Fintype.card_fin 10)

end CatLib.MoritaClassification.Actions.RankTen
