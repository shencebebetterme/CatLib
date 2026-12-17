/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:08:53 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahPentagonCenter
public import CatLib.Models.SlTwo.RacahOrientation
import Mathlib.Tactic.Ring

/-! # The two neighbors of a fundamental pentagon

The orientation selects an order on `t-1,t+1`. A nonzero Racah series
places the selected label in the level alcove and supplies both required
fusion channels. This allows one calculation for both boundary and
interior weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

variable {k : ℕ} {a b c e x p z t : Weight k}
  (hk : 1 ≤ k) (hab : (channels k).allows a b x) (hxc : (channels k).allows x c p)
  (hpe : (channels k).allows p ⟨1, Nat.lt_succ_of_le hk⟩ e) (hcz : (channels k).allows c ⟨1, Nat.lt_succ_of_le hk⟩ z)
  (hbz : (channels k).allows b z t) (hat : (channels k).allows a t e)

theorem neighborSum_eq_oriented (e p c z t : Weight k) (f : Weight k → ℂ) :
    neighborSum t f = extend f (neighborIndex e p c z t true) +
      extend f (neighborIndex e p c z t false) := by
  rw [neighborSum_eq_extend]
  by_cases h : e < p ↔ c < z <;> simp [neighborIndex, h, add_comm]

private theorem neighbor_steps (d : Bool) :
    let n := neighborIndex e p c z t d
    (n+1 = t.val ∨ (t.val : ℤ)+1 = n) ∧ (d ↔ (n < t.val ↔ (e < p ↔ c < z))) := by
  intro n
  unfold n neighborIndex
  by_cases h : e < p ↔ c < z <;> cases d <;> simp [h]

/-- The two coefficients of the balanced series recurrence. -/
def Frame.coeff (w : Frame) (k : ℕ) (d : Bool) : ℝ := if d then w.U k else w.V k

include hab hxc hpe hcz hbz hat

private theorem neighbor_radical (y : Weight k) (d : Bool) :
    let w := frame k a b c e x p z t
    (w.side d).sum k ≠ 0 →
    (w.side d).normal k (qdim k x) (qdim k y) * Real.sqrt
      ((if d then w.U k * w.P k else w.V k * w.Q k) /
        (qdim k y * qdim k c * qdim k e * qdim k t)) =
      w.common k (qdim k x) (qdim k c) (qdim k e) (qdim k t) * w.coeff k d := by
  intro w hn
  obtain ⟨_, hl, hm, hi, hj⟩ := frame_ranges hk hab hxc hpe hcz hbz hat
  cases d
  · exact Frame.normal_up (qdim_pos k x) (qdim_pos k y) (qdim_pos k c)
      (qdim_pos k e) (qdim_pos k t) hi hj hn
  · exact Frame.normal_down (qdim_pos k x) (qdim_pos k y) (qdim_pos k c)
      (qdim_pos k e) (qdim_pos k t) hl hm hn

omit hab hxc hpe hcz hbz hat in
private theorem zero_extension {n : ℤ} (g : Weight k → ℂ)
    (hn : (base k a.val b.val c.val p.val x.val n).sum k = 0) :
    extend (fun y ↦ racahF k a b c p x y * g y) n = 0 := by
  unfold extend
  split
  · rename_i h
    let y : Weight k := ⟨n.toNat, by omega⟩
    have hy : (y.val : ℤ) = n := Int.toNat_of_nonneg h.1
    have hz : racahF k a b c p x y = 0 :=
      matrix_zero_of_sum_zero (by rw [hy]; exact hn)
    exact mul_eq_zero_of_left hz _
  · rfl

/-- One term of the three-matrix path. The signed index may be outside
the alcove, in which case both sides are zero. -/
theorem neighbor_product (d : Bool) :
    let w := frame k a b c e x p z t
    extend (fun y ↦ racahF k a b c p x y * (racahF k a y ⟨1, Nat.lt_succ_of_le hk⟩ e p t *
      racahF k b c ⟨1, Nat.lt_succ_of_le hk⟩ t y z)) (neighborIndex e p c z t d) =
      ((prefactor k a b c e x p z t * (w.coeff k d * (w.side d).sum k) : ℝ) : ℂ) := by
  intro w
  let n := neighborIndex e p c z t d
  let v := base k a.val b.val c.val p.val x.val n
  let b₀ := base k a.val b.val z.val e.val x.val t.val
  have hv : v.vol k = (w.side d).vol k :=
    (neighbor_orientation (a := a) (b := b) (x := x) (t := t) hk hpe hcz d).1
  have hs : sign23 e p c z d * (-1 : ℝ)^v.m * v.sum k =
      sign4 e p c z * (-1 : ℝ)^b₀.m * (w.side d).sum k :=
    (neighbor_orientation (a := a) (b := b) (x := x) (t := t) hk hpe hcz d).2
  have hz : v.sum k = 0 ↔ (w.side d).sum k = 0 := by
    have s23 : sign23 e p c z d ≠ 0 := by unfold sign23; split <;> split <;> norm_num
    have s4 : sign4 e p c z ≠ 0 := by unfold sign4; split <;> norm_num
    simpa only [mul_eq_zero, s23, s4, zpow_ne_zero _ (show (-1 : ℝ) ≠ 0 by norm_num),
      false_or] using (iff_of_eq (congrArg (· = 0) hs))
  by_cases hn : v.sum k = 0
  · rw [zero_extension _ hn, hz.mp hn, mul_zero, mul_zero, Complex.ofReal_zero]
  obtain ⟨h₁,_,_,_,h₂,h⟩ := path_parities hk hab hxc hcz hbz hat
  obtain ⟨hstep,hd⟩ := neighbor_steps (e := e) (p := p) (c := c) (z := z) (t := t) d
  obtain ⟨h₃,h₄⟩ := h n hstep
  have hn' := (base_support hn h₁ h₂ h₃ h₄).2.2.1.bounds
  let y : Weight k := ⟨n.toNat, by omega⟩
  have hy : (y.val : ℤ) = n := Int.toNat_of_nonneg hn'.2.2.2.2.1
  have hy' : (y.val : ℤ) = neighborIndex e p c z t d := hy
  have hb : base k a.val b.val c.val p.val x.val y.val = v := by rw [hy]
  have ha := base_allows (a := a) (b := b) (c := c) (d := p) (x := x) (y := y)
    (by rw [hb]; exact hn) h₁ h₂ (by rw [hy]; exact h₃) (by rw [hy]; exact h₄)
  obtain ⟨_,_,hbc,hay⟩ := ha
  have hyt : (channels k).allows y ⟨1, Nat.lt_succ_of_le hk⟩ t := (allows_one_iff hk y t).mpr (by omega)
  have hdown : d ↔ (y < t ↔ (e < p ↔ c < z)) := by
    rw [Fin.lt_def, ← Int.ofNat_lt, hy']
    exact hd
  have hrad := neighbor_radical hk hab hxc hpe hcz hbz hat y d (mt hz.mpr hn)
  have hnorm : v.normal k (qdim k x) (qdim k y) =
      (w.side d).normal k (qdim k x) (qdim k y) := by rw [Frame.normal, hv]; rfl
  rw [← hy', extend_val, matrix_eq_normal hab hxc hbc hay,
    second_mul_third_eq hk hab hxc hpe hcz hbz hat hbc hay hyt d hdown,
    ← Complex.ofReal_mul, hb, hnorm]
  congr 1
  unfold prefactor
  dsimp only
  calc
    _ = (sign23 e p c z d * (-1 : ℝ)^v.m * v.sum k) *
        ((w.side d).normal k (qdim k x) (qdim k y) * Real.sqrt
          ((if d then w.U k * w.P k else w.V k * w.Q k) /
            (qdim k y * qdim k c * qdim k e * qdim k t))) := by ac_rfl
    _ = _ := by rw [hs, hrad]; ac_rfl

end CatLib.SlTwo.Racah
