/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

/-! # The positive eigenline of a strictly positive matrix

Maximize the scalar r for which a point v of the standard simplex satisfies
r v ≤ A v. A strict inequality in any coordinate would improve the bound
after one more multiplication by A.
-/

@[expose] public section
noncomputable section
namespace CatLib.PositiveMatrix
open Finset Matrix
variable {I : Type*} [Fintype I] [Nonempty I] (A : Matrix I I ℝ) (hA : ∀ i j, 0 < A i j)

private def probabilityVectors (I : Type*) [Fintype I] : Set (I → ℝ) :=
  Set.Icc 0 1 ∩ {v | ∑ i, v i = 1}

include hA
omit [Nonempty I] in
private theorem feasible_bound {d : I → ℝ} (hd : d ∈ probabilityVectors I) {r : ℝ}
    (hr : ∀ i, r*d i ≤ ∑ j, A i j*d j) : r ≤ ∑ i, ∑ j, A i j := by
  calc
    r = ∑ i, r*d i := by rw [← Finset.mul_sum, hd.2, mul_one]
    _ ≤ ∑ i, ∑ j, A i j * d j := Finset.sum_le_sum fun i _ => hr i
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (hA i j).le (hd.1.2 j)

/-- A strictly positive real matrix has a strictly positive eigenvector. -/
theorem exists_normalized_positive_eigenvector :
    ∃ (r : ℝ) (d : I → ℝ), 0 < r ∧ (∀ i, 0 < d i) ∧ A *ᵥ d = r • d ∧ (∑ i, d i) = 1 ∧ r ≤ ∑ i, ∑ j, A i j := by
  classical
  let M := ∑ i, ∑ j, A i j
  let K := (Set.Icc 0 M ×ˢ probabilityVectors I) ∩
    {v : ℝ × (I → ℝ) | ∀ i, v.1 * v.2 i ≤ ∑ j, A i j * v.2 j}
  have compact : IsCompact K := by
    have hc : IsCompact (probabilityVectors I) := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
    apply (isCompact_Icc.prod hc).inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  let l := Classical.arbitrary I
  let v (i : I) : ℝ := if i = l then 1 else 0
  have hv : v ∈ probabilityVectors I := ⟨⟨fun i => by change 0 ≤ if i = l then 1 else 0; split <;> norm_num,
    fun i => by change (if i = l then 1 else 0) ≤ 1; split <;> norm_num⟩, by simp [v]⟩
  have feas : (0, v) ∈ K := by
    refine ⟨⟨⟨le_rfl, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hA i j).le⟩, hv⟩, ?_⟩
    intro i
    simpa using Finset.sum_nonneg (s := Finset.univ) (fun j _ => mul_nonneg (hA i j).le (hv.1.1 j))
  obtain ⟨⟨r, d⟩, hrd, hmax⟩ := compact.exists_isMaxOn ⟨_, feas⟩ continuous_fst.continuousOn
  have hd : d ∈ probabilityVectors I := hrd.1.2
  let u (i : I) := ∑ j, A i j * d j
  have hu (i) : r * d i ≤ u i := hrd.2 i
  have nd : ∃ k, 0 < d k := by
    by_contra! h
    have sum : ∑ k, d k = 1 := hd.2
    simp [fun k => le_antisymm (h k) (hd.1.1 k)] at sum
  obtain ⟨k, hk⟩ := nd
  have pos (i) : 0 < u i := Finset.sum_pos' (fun j _ => mul_nonneg (hA i j).le (hd.1.1 j))
    ⟨k, Finset.mem_univ _, mul_pos (hA i k) hk⟩
  have eq (l) : u l = r * d l := by
    by_contra h
    have lt := lt_of_le_of_ne (hu l) (Ne.symm h)
    let f (i : I) := (∑ j, A i j * u j) / u i
    have imp (i) : r < f i := by
      apply (lt_div_iff₀ (pos i)).mpr
      calc
        r * u i = ∑ j, A i j * (r * d j) := by dsimp [u]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        _ < _ := Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hu j) (hA i j).le)
          ⟨l, Finset.mem_univ _, mul_lt_mul_of_pos_left lt (hA i l)⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    let D := ∑ t, u t
    have hD : 0 < D := Finset.sum_pos (fun t _ => pos t) Finset.univ_nonempty
    let w (i : I) := u i / D
    have hw : w ∈ probabilityVectors I := ⟨⟨fun t => (div_pos (pos t) hD).le,
      fun t => (div_le_one hD).mpr (Finset.single_le_sum (fun j _ => (pos j).le) (Finset.mem_univ t))⟩, by
      change (∑ t, u t / D) = 1
      rw [← Finset.sum_div]; exact div_self hD.ne'⟩
    have step (i) : f j * w i ≤ ∑ t, A i t * w t := by
      have hmin := (le_div_iff₀ (pos i)).mp (hj i (Finset.mem_univ _))
      simpa only [w, mul_div_assoc', ← Finset.sum_div] using (div_le_div_of_nonneg_right hmin hD.le)
    have hnext : (f j, w) ∈ K := ⟨⟨⟨hrd.1.1.1.trans (imp j).le, feasible_bound A hA hw step⟩, hw⟩, step⟩
    exact (not_lt_of_ge (hmax hnext)) (imp j)
  have hr : 0 < r := pos_of_mul_pos_left ((eq k) ▸ pos k) hk.le
  exact ⟨r,d,hr,fun i => pos_of_mul_pos_right ((eq i) ▸ pos i) hr.le, funext eq, hd.2, hrd.1.1.2⟩

/-- A strictly positive matrix has a positive Perron eigenvector. -/
theorem exists_positive_eigenvector :
    ∃ (r : ℝ) (d : I → ℝ), 0 < r ∧ (∀ i, 0 < d i) ∧ A *ᵥ d = r • d := by
  obtain ⟨r, d, hr, hd, eq, _, _⟩ := exists_normalized_positive_eigenvector A hA
  exact ⟨r, d, hr, hd, eq⟩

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
