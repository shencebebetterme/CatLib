/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:42:42 +08:00
-/
module

public import CatLib.LinearAlgebra.YoungDensityEquality

/-! # Uniform densities in the interior equality case

Each pair of positive coordinates occurs on a common positive
kernel entry. The equality of the pairwise products forces all
three densities to be constant on their respective supports,
with a common positive value.
-/

@[expose] public section
noncomputable section
namespace CatLib.WeightedLp
open Finset
set_option maxHeartbeats 550000
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {u : I → ℝ} {v : J → ℝ} {w : K → ℝ}
    {T : I → J → K → ℝ} {a b c : ℝ}
    {x : I → ℝ} {y : J → ℝ} {z : K → ℝ}

theorem marginal_joint (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hx : Density u x) (hy : Density v y)
    (m : ∀ i j, ∑ k, T i j k ≤ 1 * u i * v j)
    (h : 1 ≤ ∑ i, ∑ j, ∑ k, T i j k * (x i * y j))
    {i : I} {j : J} (pi : 0 < x i) (pj : 0 < y j) : ∃ k, T i j k ≠ 0 := by
  have l i j : ∑ k, T i j k * (x i*y j) ≤ u i*x i * (v j*y j) := by
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (m i j) (mul_nonneg (hx.1 _) (hy.1 _))).trans_eq
      (by ring)
  have e : (∑ i, ∑ j, ∑ k, T i j k * (x i*y j)) = ∑ i, ∑ j, u i*x i * (v j*y j) := by
    refine le_antisymm (sum_le_sum fun i _ => sum_le_sum fun j _ => l i j) (le_trans ?_ h)
    simp_rw [← mul_sum,← sum_mul]
    exact (mul_le_of_le_one_right (sum_nonneg fun i _ => mul_nonneg (hu i).le (hx.1 i))
      hy.2).trans hx.2
  have g := (sum_eq_sum_iff_of_le (fun i _ => sum_le_sum fun j _ => l i j)).mp e i (mem_univ _)
  have r := (sum_eq_sum_iff_of_le (fun j _ => l i j)).mp g j (mem_univ _)
  by_contra! k
  simp only [k,zero_mul,sum_const_zero] at r
  exact (mul_pos (mul_pos (hu _) pi) (mul_pos (hv _) pj)).ne r

theorem Marginals.uniform (m : Marginals u v w 1 T)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hw : ∀ k, 0 < w k)
    (ha : a < 1) (hb : b < 1) (hc : c < 1) (eq : a+b+c = 2)
    (hx : Density u x) (hy : Density v y) (hz : Density w z)
    (sat : (∑ k, ∑ i, ∑ j, T i j k * (x i^a * y j^b * z k^c)) = 1) :
    ∃ d : ℝ, 0 < d ∧ (∀ i, 0 < x i → x i = d) ∧ (∀ j, 0 < y j → y j = d) ∧
      (∀ k, 0 < z k → z k = d) := by
  have r := m.rigid hu hv hw ha hb hc eq hx hy hz sat
  have p : 1 ≤ ∑ k, ∑ i, ∑ j, T i j k * (x i*y j) := by
    refine sat.symm.le.trans (sum_le_sum fun k _ => sum_le_sum fun i _ =>
      sum_le_sum fun j _ => ?_)
    by_cases n : T i j k = 0
    · rw [n,zero_mul,zero_mul]
    obtain ⟨l,g⟩ := r i j k n
    apply mul_le_mul_of_nonneg_left _ (m.nonneg _ _ _)
    refine (three_density (hx.1 _) (hy.1 _) (hz.1 _) ha.le hb.le hc.le eq).trans_eq ?_
    rw [l,g]
    linear_combination -(x i*y j) * eq
  have q : 1 ≤ ∑ i, ∑ k, ∑ j, T i j k * (x i*z k) := by
    rw [sum_comm]
    refine p.trans_eq (sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    by_cases n : T i j k = 0
    · rw [n,zero_mul,zero_mul]
    rw [(r i j k n).2]
  rw [sum_comm] at p
  have l : 1 ≤ ∑ i, ∑ j, ∑ k, T i j k * (x i*y j) :=
    p.trans_eq (sum_congr rfl fun _ _ => sum_comm)
  have e {i j} (pi : 0 < x i) (pj : 0 < y j) : x i = y j := by
    obtain ⟨k,n⟩ := marginal_joint hu hv hx hy m.sum_right l pi pj
    obtain ⟨l,g⟩ := r i j k n
    rw [mul_comm (y j)] at l
    exact (mul_right_cancel₀ pj.ne' l).symm.trans (mul_left_cancel₀ pi.ne' g)
  obtain ⟨i,pi⟩ : ∃ i, 0 < x i := by
    by_contra! h
    simp only [fun i => le_antisymm (h i) (hx.1 i),zero_mul,mul_zero,sum_const_zero] at p
    exact one_pos.not_ge p
  obtain ⟨j,pj⟩ : ∃ j, 0 < y j := by
    by_contra! h
    simp only [fun j => le_antisymm (h j) (hy.1 j),mul_zero,sum_const_zero] at p
    exact one_pos.not_ge p
  refine ⟨x i,pi,fun _ h => (e h pj).trans (e pi pj).symm,fun _ h => (e pi h).symm,?_⟩
  intro k pk
  obtain ⟨s,ns⟩ := marginal_joint (T := fun i k j => T i j k) hu hw hx hz m.sum_middle q pi pk
  obtain ⟨f,g⟩ := r i s k ns
  have v := mul_left_cancel₀ pi.ne' g
  rw [← v] at f
  exact mul_right_cancel₀ pk.ne' f

end CatLib.WeightedLp
