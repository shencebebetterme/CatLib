/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:05:31 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahVolume
public import CatLib.Models.SlTwo.RacahPentagonFactors

/-! # Orienting the neighboring factorial sums

The summation label is `t ± 1`. If the two external steps have opposite
sign, one of the oriented frames differs from its neighbor by a simultaneous
translation by one. Translation preserves all factorial differences, but
negates the alternating sum. The sign of the fundamental entries cancels
this change together with the change of external half-perimeter.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah
variable {k : ℕ} {a b c e x p z t : Weight k}

/-- The formal intermediate weight for the down (`true`) or up (`false`)
term, retaining `-1` and `k+1` at the ends of the alcove. -/
def neighborIndex (e p c z t : Weight k) (d : Bool) : ℤ :=
  if d ↔ (e < p ↔ c < z) then (t.val : ℤ)-1 else (t.val : ℤ)+1

/-- Select the adjacent pair of shifted bounds of a frame. -/
def Frame.side (w : Frame) (d : Bool) : Frame := if d then w.down else w.up

private theorem oriented_bounds (hk : 1 ≤ k)
    (hpe : (channels k).allows p ⟨1, by omega⟩ e)
    (hcz : (channels k).allows c ⟨1, by omega⟩ z) (d : Bool) :
    let w := frame k a b c e x p z t
    let v := base k a.val b.val c.val p.val x.val (neighborIndex e p c z t d)
    let v' := v.orient (decide (e < p)) (decide (c < z))
    (if p < e ∧ c < z ∧ ¬d then v'.shift else v') =
      (if e < p ∧ z < c ∧ d then (w.side d).shift else w.side d) := by
  rw [allows_one_iff hk] at hpe hcz
  have hp' : (p < e) = (¬e < p) := by apply propext; simp only [Fin.lt_def]; omega
  have hz' : (z < c) = (¬c < z) := by apply propext; simp only [Fin.lt_def]; omega
  by_cases hp : e < p <;> by_cases hz : c < z <;> cases d
  all_goals
    simp [frame, base, Frame.orient, Frame.side, Frame.down, Frame.up, Frame.shift,
      neighborIndex, hp', hz', hp, hz]
    simp only [Fin.lt_def] at hp hz
    omega

private theorem neighbor_sign (hk : 1 ≤ k)
    (hpe : (channels k).allows p ⟨1, by omega⟩ e)
    (hcz : (channels k).allows c ⟨1, by omega⟩ z) (d : Bool) :
    let b₀ := base k a.val b.val z.val e.val x.val t.val
    let v := base k a.val b.val c.val p.val x.val (neighborIndex e p c z t d)
    (-1 : ℝ)^v.m = (if e < p ↔ c < z then (-1 : ℝ)^b₀.m else -(-1 : ℝ)^b₀.m) := by
  rw [allows_one_iff hk] at hpe hcz
  intro b₀ v
  by_cases hp : e < p <;> by_cases hz : c < z
  all_goals
    simp only [hp, hz, iff_true, iff_false, not_true, ite_false, ite_true]
    simp only [Fin.lt_def] at hp hz
  · rw [show v.m = b₀.m by dsimp [v, b₀, base]; omega]
  · rw [show v.m = b₀.m + 1 by dsimp [v, b₀, base]; omega, zpow_add₀ (by norm_num)]
    simp
  · rw [show v.m = b₀.m - 1 by dsimp [v, b₀, base]; omega, zpow_sub₀ (by norm_num)]
    simp [div_eq_mul_inv]
  · rw [show v.m = b₀.m by dsimp [v, b₀, base]; omega]

/-- Match the volume and signed alternating sum on a neighboring path with
the corresponding side of the oriented recurrence. -/
theorem neighbor_orientation (hk : 1 ≤ k)
    (hpe : (channels k).allows p ⟨1, by omega⟩ e)
    (hcz : (channels k).allows c ⟨1, by omega⟩ z) (d : Bool) :
    let b₀ := base k a.val b.val z.val e.val x.val t.val
    let w := frame k a b c e x p z t
    let v := base k a.val b.val c.val p.val x.val (neighborIndex e p c z t d)
    v.vol k = (w.side d).vol k ∧
      sign23 e p c z d * (-1 : ℝ)^v.m * v.sum k =
        sign4 e p c z * (-1 : ℝ)^b₀.m * (w.side d).sum k := by
  intro b₀ w v
  have eq := oriented_bounds (a := a) (b := b) (x := x) (t := t) hk hpe hcz d
  have hv := congrArg (fun q : Frame ↦ q.vol k) eq
  have hs := congrArg (fun q : Frame ↦ q.sum k) eq
  have hsg := neighbor_sign (a := a) (b := b) (x := x) (t := t) hk hpe hcz d
  rw [allows_one_iff hk] at hpe hcz
  have hp' : (p < e) = (¬e < p) := by apply propext; simp only [Fin.lt_def]; omega
  have hz' : (z < c) = (¬c < z) := by apply propext; simp only [Fin.lt_def]; omega
  change (-1 : ℝ)^v.m = (if e < p ↔ c < z then (-1 : ℝ)^b₀.m else -(-1 : ℝ)^b₀.m) at hsg
  rw [hsg]
  by_cases hp : e < p <;> by_cases hz : c < z <;> cases d
  all_goals
    simp [hp', hz', hp, hz] at hv hs
    refine ⟨hv, ?_⟩
    try rw [neg_eq_iff_eq_neg] at hs
    simp [v, w, sign23, sign4, hp', hz', hp, hz, hs]

end CatLib.SlTwo.Racah
