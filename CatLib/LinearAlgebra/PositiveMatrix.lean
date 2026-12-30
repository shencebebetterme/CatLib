/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.LinearAlgebra.PerronCone
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

/-! # The positive eigenline of a strictly positive matrix

Apply the general closed-cone Perron theorem to the positive orthant.
-/

@[expose] public section
noncomputable section
namespace CatLib.PositiveMatrix
open Finset Matrix
variable {I : Type*} [Fintype I] [Nonempty I] (A : Matrix I I ℝ) (hA : ∀ i j, 0 < A i j)

include hA

omit [Nonempty I] in
theorem mulVec_strict {x : I → ℝ} (hx : 0 < x) (i : I) : 0 < (A *ᵥ x) i := by
  obtain ⟨hn,j,hj⟩ := Pi.lt_def.mp hx
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hA i k).le (hn k))
    ⟨j,mem_univ _,mul_pos (hA i j) hj⟩

theorem stronglyPositive : PerronCone.StronglyPositive A.mulVecLin := by
  intro x hx
  have p := mulVec_strict A hA hx
  refine ⟨Pi.lt_def.mpr ⟨fun i => (p i).le,Classical.arbitrary I,p _⟩,?_⟩
  intro y hy
  let f := fun i => (A *ᵥ x) i / (1 + y i)
  have q (i) : 0 < 1 + y i := add_pos_of_pos_of_nonneg one_pos (hy.le i)
  obtain ⟨j,_,m⟩ := univ.exists_min_image f univ_nonempty
  have h : 0 < f j := div_pos (p j) (q j)
  refine ⟨f j,h,fun i => ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) h.le).trans
    ((le_div_iff₀ (q i)).mp (m i (mem_univ i)))

/-- A strictly positive matrix has a positive Perron eigenvector. -/
theorem exists_positive_eigenvector :
    ∃ (r : ℝ) (d : I → ℝ), 0 < r ∧ (∀ i, 0 < d i) ∧ A *ᵥ d = r • d := by
  obtain ⟨r,x,hr,hx,e,_⟩ := PerronCone.eigenline (stronglyPositive A hA)
    (zero_lt_one : (0 : I → ℝ) < 1)
  rw [mulVecLin_apply] at e
  refine ⟨r,x,hr,fun i => ?_,e⟩
  have p := mulVec_strict A hA hx i
  rw [e,Pi.smul_apply,smul_eq_mul] at p
  exact pos_of_mul_pos_right p hr.le

/-- Normalize the eigenline in the standard simplex and bound its eigenvalue. -/
theorem exists_normalized_positive_eigenvector :
    ∃ (r : ℝ) (d : I → ℝ), 0 < r ∧ (∀ i, 0 < d i) ∧ A *ᵥ d = r • d ∧
      (∑ i, d i) = 1 ∧ r ≤ ∑ i, ∑ j, A i j := by
  obtain ⟨r,x,hr,hx,e⟩ := exists_positive_eigenvector A hA
  let t := ∑ i, x i
  have p : 0 < t := sum_pos (fun i _ => hx i) univ_nonempty
  let d := t⁻¹ • x
  have hd (i) : 0 < d i := mul_pos (inv_pos.mpr p) (hx i)
  have eq : A *ᵥ d = r • d := by rw [show d = t⁻¹ • x from rfl,mulVec_smul,e,smul_comm]
  have s : ∑ i, d i = 1 := by
    simp only [d,Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact inv_mul_cancel₀ p.ne'
  refine ⟨r,d,hr,hd,eq,s,?_⟩
  calc
    r = ∑ i, (A *ᵥ d) i := by simp only [eq,Pi.smul_apply,smul_eq_mul,← mul_sum,s,mul_one]
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_of_le_one_right (hA i j).le
        ((single_le_sum (f := d) (fun k _ => (hd k).le) (mem_univ j)).trans s.le)

/-- Any real eigenvector with the same eigenvalue as a positive vector is
a scalar multiple of it. -/
theorem eigenvector_proportional {r : ℝ} {d v : I → ℝ} (hd : ∀ i, 0 < d i)
    (ed : A *ᵥ d = r • d) (ev : A *ᵥ v = r • v) : ∃ c : ℝ, ∀ i, v i = c*d i := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => v i/d i) Finset.univ_nonempty
  let c := v j / d j
  have hj' : v j = c*d j := (div_mul_cancel₀ _ (hd j).ne').symm
  have bound (i) : v i ≤ c*d i := (div_le_iff₀ (hd i)).mp (hj i (Finset.mem_univ _))
  refine ⟨c, fun i => by
    by_contra h
    have strict := lt_of_le_of_ne (bound i) h
    have eqd : ∑ k, A j k * d k = r*d j := congrFun ed j
    have eqv : ∑ k, A j k * v k = r*v j := congrFun ev j
    have lim : ∑ k, A j k * v k < ∑ k, A j k * (c*d k) :=
      Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (bound k) (hA j k).le)
        ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left strict (hA j i)⟩
    simp_rw [mul_left_comm (A j _) c] at lim
    rw [← Finset.mul_sum, eqd, eqv, hj'] at lim
    linarith only [lim, mul_left_comm r c (d j)]⟩

end CatLib.PositiveMatrix
