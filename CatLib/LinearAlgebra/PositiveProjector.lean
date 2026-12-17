/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:08:22 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveMatrix

/-! # Columns of a nonnegative symmetric projection

The support of each nonzero column of a nonnegative symmetric matrix
satisfying `M² = r M` is a strictly positive diagonal block. Its positive
eigenvector fixes the normalization of the column.
-/

@[expose] public section
open Matrix Finset
namespace CatLib.PositiveMatrix
variable {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) (r : ℝ)
  (nn : ∀ i j, 0 ≤ M i j) (sym : Mᵀ = M) (sqM : M * M = r • M)
  (hr : 0 < r) (hv : ∀ i, 0 < v i) (eig : M *ᵥ v = r • v)
include nn sym sqM hr hv eig

/-- The diagonal entry times the squared eigenvector mass on its column
support equals the eigenvalue times the squared eigenvector coordinate. -/
theorem diagonal_mul_mass (u : ι) (hu : 0 < M u u) :
    M u u * (∑ i ∈ univ.filter (fun i => 0 < M i u), v i ^ 2) = r * v u ^ 2 := by
  classical
  let J := {i : ι // 0 < M i u}
  let e : J := ⟨u,hu⟩
  let : Nonempty J := ⟨e⟩
  let B : Matrix J J ℝ := M.submatrix (Subtype.val : J → ι) Subtype.val
  have swap (i j : ι) : M j i = M i j := congrFun (congrFun sym i) j
  have square (i j : ι) : ∑ l, M i l * M l j = r * M i j := congrFun (congrFun sqM i) j
  have propagate {i j l : ι} (a : 0 < M i l) (b : 0 < M l j) : 0 < M i j := by
    have h : 0 < ∑ x, M i x * M x j := sum_pos' (fun x _ => mul_nonneg (nn ..) (nn ..)) ⟨l,mem_univ _,mul_pos a b⟩
    rw [square] at h
    exact pos_of_mul_pos_right h hr.le
  have pos (i j : J) : 0 < B i j := propagate i.property ((swap _ _).symm ▸ j.property : 0 < M u j)
  have vanish (i : J) (j : ι) (hj : ¬0 < M j u) : M i j = 0 := by
    by_contra ne
    exact hj (propagate ((swap _ _) ▸ lt_of_le_of_ne (nn i j) (Ne.symm ne) : 0 < M j i) i.property)
  have sums (i : J) (w : ι → ℝ) : ∑ j : J, B i j * w j = ∑ j : ι, M i j * w j := by
    change (∑ j : {j // 0 < M j u}, (fun a : ι => M i a * w a) j.val) = _
    refine (sum_subtype (univ.filter (fun j => 0 < M j u)) (by simp : ∀ j, j ∈ univ.filter (fun j => 0 < M j u) ↔ 0 < M j u) (fun a => M i a * w a)).symm.trans ?_
    apply sum_subset (subset_univ _)
    intro j _ hj
    rw [vanish i j (by simpa using hj), zero_mul]
  have ep : B *ᵥ (fun i : J => v i) = r • (fun i : J => v i) := by
    funext i
    exact (sums i v).trans (congrFun eig i)
  have ec : B *ᵥ (fun i : J => M i u) = r • (fun i : J => M i u) := by
    funext i
    exact (sums i (M · u)).trans (square i u)
  obtain ⟨c,hc⟩ := eigenvector_proportional B pos (fun i => hv i) ep ec
  have h := (sums e v).trans (congrFun eig u)
  change ∑ j : J, M u j * v j = r * v u at h
  have col (j : J) : M u j = c * v j := (swap j u).trans (hc j)
  simp_rw [col, mul_assoc, ← sq, ← mul_sum] at h
  rw [sum_subtype _ (by simp : ∀ j, j ∈ univ.filter (fun j => 0 < M j u) ↔ 0 < M j u), hc e]
  change (c * v u) * (∑ j : J, v j ^ 2) = _
  calc
    _ = (c * ∑ j : J, v j ^ 2) * v u := by ring
    _ = _ := by rw [h]; ring

end CatLib.PositiveMatrix
