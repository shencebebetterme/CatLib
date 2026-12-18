/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:11:20 +08:00
-/
module

public import CatLib.LinearAlgebra.PerronFrobenius
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Bounding spectral outliers by exceptional rows -/

@[expose] public section
noncomputable section
namespace CatLib.SpectralOutliers
open Finset Matrix
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {I J : Type*} [Fintype I] [Fintype J] {A : Matrix I I ℝ}

theorem symm_pair (h : A.IsSymm) (x y : I → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by simpa only [h.eq] using dotProduct_transpose_mulVec A x y

theorem square_pos {x : I → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

/-- Real symmetric matrices admit a real eigenvector for each complex eigenvalue. -/
theorem real_vector (h : A.IsSymm) {w : I → ℂ} (hw : w ≠ 0) {z : ℂ}
    (e : A.map Complex.ofReal *ᵥ w = z • w) :
    ∃ v : I → ℝ, v ≠ 0 ∧ A *ᵥ v = z.re • v ∧ (z.re : ℂ) = z := by
  let x (i : I) := (w i).re
  let y (i : I) := (w i).im
  have nz : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! bad
    exact hw (funext fun i => Complex.ext (congrFun bad.1 i) (congrFun bad.2 i))
  have a : A *ᵥ x = z.re • x - z.im • y := by
    ext i
    simpa [mulVec,dotProduct,x,y,Complex.re_sum,Complex.mul_re] using congrArg Complex.re (congrFun e i)
  have b : A *ᵥ y = z.re • y + z.im • x := by
    ext i
    simpa [mulVec,dotProduct,x,y,Complex.im_sum,Complex.mul_im] using congrArg Complex.im (congrFun e i)
  have c := symm_pair h x y
  rw [a,b,dotProduct_add,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,dotProduct_comm y x] at c
  simp only [smul_eq_mul] at c
  have pos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    rcases nz with hn | hn
    · exact add_pos_of_pos_of_nonneg (square_pos hn) (sum_nonneg fun i _ => mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => mul_self_nonneg _) (square_pos hn)
  have zi : z.im = 0 := (mul_eq_zero.mp (show z.im * (x ⬝ᵥ x + y ⬝ᵥ y) = 0 by linarith)).resolve_right pos.ne'
  have zr : (z.re : ℂ) = z := Complex.ext rfl zi.symm
  rcases nz with hn | hn
  · exact ⟨x,hn,by simpa [zi] using a,zr⟩
  · exact ⟨y,hn,by simpa [zi] using b,zr⟩

/-- On vectors vanishing at exceptional rows before and after multiplication,
a row bound controls the squared Euclidean norm. -/
theorem restricted (h : A.IsSymm) (p : ∀ i j, 0 ≤ A i j) (s : Finset I)
    {b : ℝ} (hb : 0 ≤ b) (rows : ∀ i ∉ s, ∑ j, A i j ≤ b)
    (x : I → ℝ) (hx : ∀ i ∈ s, x i = 0) (hy : ∀ i ∈ s, (A *ᵥ x) i = 0) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ b ^ 2 * (x ⬝ᵥ x) := by
  have e (i : I) : (A *ᵥ x) i * (A *ᵥ x) i ≤ b * ∑ j, A i j * x j ^ 2 := by
    have pos : ∀ j ∈ univ, 0 ≤ A i j * x j ^ 2 :=
      fun j _ => mul_nonneg (p i j) (sq_nonneg _)
    by_cases hi : i ∈ s
    · rw [hy i hi,zero_mul]
      exact mul_nonneg hb (sum_nonneg pos)
    rw [← sq]
    exact (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun j => A i j * x j)
      (fun j _ => p i j) pos (fun j _ => by apply le_of_eq; ring)).trans
      (mul_le_mul_of_nonneg_right (rows i hi) (sum_nonneg pos))
  refine (sum_le_sum (s := univ) (fun i _ => e i)).trans ?_
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [dotProduct,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul,← sq]
  by_cases hj : j ∈ s
  · simp [hx j hj]
  simp_rw [show ∀ i, A i j = A j i from fun i => h.apply j i]
  exact mul_le_mul_of_nonneg_right (rows j hj) (sq_nonneg _)

theorem orthogonal (h : A.IsSymm) {x y : I → ℝ} {a b : ℝ}
    (hx : A *ᵥ x = a • x) (hy : A *ᵥ y = b • y) (ne : a ≠ b) : x ⬝ᵥ y = 0 := by
  have c := symm_pair h x y
  rw [hx,hy,dotProduct_smul,dotProduct_smul,dotProduct_comm y x] at c
  exact (mul_eq_zero.mp (show (a-b)*(x ⬝ᵥ y) = 0 by rw [sub_mul]; exact sub_eq_zero.mpr c.symm)).resolve_left
    (sub_ne_zero.mpr ne)

private theorem pythagoras (v : J → I → ℝ) (ort : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0)
    (a : J → ℝ) :
    (∑ i, a i • v i) ⬝ᵥ (∑ i, a i • v i) = ∑ i, a i ^ 2 * (v i ⬝ᵥ v i) := by
  rw [sum_dotProduct]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_sum,sum_eq_single i]
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]
  · intro j _ ne
    simp [smul_dotProduct,dotProduct_smul,ort i j ne.symm]
  · simp

/-- At most twice the number of exceptional rows can have distinct
eigenvalues outside the row bound. Restrict each eigenvector and its
image to those rows. The resulting pairs are linearly independent. -/
theorem card_le (h : A.IsSymm) (p : ∀ i j, 0 ≤ A i j) (s : Finset I)
    {b : ℝ} (hb : 0 ≤ b) (rows : ∀ i ∉ s, ∑ j, A i j ≤ b)
    (r : J → ℝ) (v : J → I → ℝ) (inj : Function.Injective r)
    (ev : ∀ i, A *ᵥ v i = r i • v i) (nz : ∀ i, v i ≠ 0)
    (big : ∀ i, b ^ 2 < r i ^ 2) : Fintype.card J ≤ 2 * s.card := by
  let w (i : J) : (s → ℝ) × (s → ℝ) :=
    (fun j => v i j.val,fun j => r i * v i j.val)
  have ort (i j : J) (ne : i ≠ j) : v i ⬝ᵥ v j = 0 :=
    orthogonal h (ev i) (ev j) (inj.ne ne)
  have li : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    let x := ∑ i, c i • v i
    have y : A *ᵥ x = ∑ i, (c i * r i) • v i := by
      change A.mulVecLin (∑ i, c i • v i) = _
      simp only [map_sum,map_smul,mulVecLin_apply,ev,smul_smul]
    have a (i : I) (hi : i ∈ s) : x i = 0 := by
      simpa [x,w,Prod.fst_sum,_root_.sum_apply] using congrFun (congrArg Prod.fst hc) (⟨i,hi⟩ : s)
    have d (i : I) (hi : i ∈ s) : (A *ᵥ x) i = 0 := by
      rw [y]
      simpa [w,Prod.snd_sum,_root_.sum_apply,mul_assoc] using congrFun (congrArg Prod.snd hc) (⟨i,hi⟩ : s)
    have le := restricted h p s hb rows x a d
    rw [y,pythagoras v ort,pythagoras v ort,mul_sum] at le
    by_contra bad
    apply le.not_gt
    apply sum_lt_sum
    · intro i _
      have z := mul_nonneg (sq_nonneg (c i)) (square_pos (nz i)).le
      nlinarith only [mul_le_mul_of_nonneg_right (big i).le z]
    · refine ⟨j,mem_univ _,?_⟩
      have z := mul_pos (sq_pos_of_ne_zero bad) (square_pos (nz j))
      nlinarith only [mul_lt_mul_of_pos_right (big j) z]
  simpa [Module.finrank_prod,Module.finrank_pi,two_mul] using li.fintype_card_le_finrank

end CatLib.SpectralOutliers
