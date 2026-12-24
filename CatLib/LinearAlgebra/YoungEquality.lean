/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:43:56 +08:00
-/
module

public import CatLib.LinearAlgebra.FlatDensity
public import CatLib.LinearAlgebra.YoungUniform

/-! # Young equality for a kernel with subprobability marginals

Equality at a single interior triple forces equality at every
admissible triple, including the endpoints. The kernel only
needs to dominate the output pointwise in norm.
-/

@[expose] public section
noncomputable section
namespace CatLib.WeightedLp
open Finset
set_option maxHeartbeats 600000
variable {I J K E F G : Type*} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {u : I → ℝ} {v : J → ℝ} {w : K → ℝ} {T : I → J → K → ℝ}
    {a b r : ℝ} {f : I → E} {g : J → F} {h : K → G}

theorem Marginals.young_equality (m : Marginals u v w 1 T)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hw : ∀ k, 0 < w k)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (eq : a+b = 1+r)
    (nf : f ≠ 0) (ng : g ≠ 0)
    (bound : ∀ k, w k * ‖h k‖ ≤ ∑ i, ∑ j, T i j k * (‖f i‖ * ‖g j‖))
    (e : lp w r h = lp u a f * lp v b g)
    {a' b' r' : ℝ} (ha' : a' ∈ Set.Icc (0:ℝ) 1) (hb' : b' ∈ Set.Icc (0:ℝ) 1)
    (hr' : r' ∈ Set.Icc (0:ℝ) 1) (eq' : a'+b' = 1+r') :
    lp w r' h = lp u a' f * lp v b' g := by
  have p := mul_pos (lp_pos hu a nf) (lp_pos hv b ng)
  have nh : h ≠ 0 := by
    intro z
    have q := p.trans_eq e.symm
    simp [z,lp,hr.1.ne',Real.zero_rpow (inv_pos.mpr hr.1).ne',Real.zero_rpow hr.1.ne'] at q
  obtain ⟨x,hx,tx,fx⟩ := density_eq hu ha.1 nf
  obtain ⟨y,hy,ty,gy⟩ := density_eq hv hb.1 ng
  obtain ⟨z,hz,tz,hz'⟩ := density_eq hw hr.1 nh
  have sat : (∑ k, ∑ i, ∑ j, T i j k * (x i^a * y j^b * z k^(1-r))) = 1 := by
    apply le_antisymm (m.densities hu hv hw zero_le_one ha.2.le hb.2.le
      (sub_le_self _ hr.1.le) (by linarith) ⟨hx,tx.le⟩ ⟨hy,ty.le⟩ ⟨hz,tz.le⟩)
    apply le_of_mul_le_mul_right _ p
    conv_lhs => rw [one_mul,← e,← exact_pairing ⟨hr.1.le,hr.2.le⟩ hz tz hz']
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    refine (mul_le_mul_of_nonneg_right (bound k) (Real.rpow_nonneg (hz _) _)).trans_eq ?_
    simp only [sum_mul,fx,gy]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  obtain ⟨d,hd,cx,cy,cz⟩ := m.uniform hu hv hw ha.2 hb.2 (sub_lt_self _ hr.1)
    (by linarith) ⟨hx,tx.le⟩ ⟨hy,ty.le⟩ ⟨hz,tz.le⟩ sat
  rw [lp_flat hu ha.1 hx tx fx hd cx ha',lp_flat hv hb.1 hy ty gy hd cy hb',
    lp_flat hw hr.1 hz tz hz' hd cz hr',e,show r-r' = a-a'+(b-b') by linarith,
    Real.rpow_add hd]
  ring

end CatLib.WeightedLp
