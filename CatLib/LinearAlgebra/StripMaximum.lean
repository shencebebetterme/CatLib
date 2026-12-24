/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:28:48 +08:00
-/
module

public import CatLib.LinearAlgebra.StripCurve
public import Mathlib.Analysis.Complex.Schwarz

/-! # Equality at the boundary of a strip

On the disk with diameter `[0,1]`, Schwarz's lemma forces a strict
linear decrease along the positive real axis unless the function
is constant. This detects equality in differentiated interpolation
estimates at the boundary of the strip.
-/

@[expose] public section
noncomputable section
namespace CatLib.StripRegular
open Complex Metric Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 450000
variable {f : ℂ → ℂ} (hf : StripRegular f)
    (hb : ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → ‖f z‖ ≤ 1)
local notation "c" => ((↑(1/2 : ℝ)) : ℂ)
local notation "U" => ball c (1/2)

theorem disk_subset {z : ℂ} (h : z ∈ U) : z.re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_ball,dist_eq_norm] at h
  have k := (abs_re_le_norm (z-c)).trans_lt h
  rw [sub_re,ofReal_re,abs_lt] at k
  constructor <;> linarith

theorem disk_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : (x : ℂ) ∈ U := by
  rw [mem_ball,dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [hx.1,hx.2]

theorem end_mem : (1 : ℂ) ∈ closure U := by
  rw [closure_ball _ (by norm_num : (1:ℝ)/2 ≠ 0),mem_closedBall,dist_eq_norm,← ofReal_one,
    ← ofReal_sub,norm_real,Real.norm_eq_abs]
  norm_num

include hf hb in
theorem end_of_interior {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : ‖f x‖ = 1) :
    f 1 = f x :=
  Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm (convex_ball c (1/2)).isPreconnected
    isOpen_ball hf.diff.diffContOnCl (disk_mem hx)
    (fun _ hz => (hb _ (disk_subset hz)).trans_eq h.symm) end_mem

theorem small_step {d : ℂ} (hd : HasDerivAt f d 0) {r : ℝ} (pr : 0 < r) :
    ∃ x : ℝ, 0 < x ∧ x < 1/2 ∧ ‖f x - f 0 - x*d‖ ≤ r*x := by
  obtain ⟨ε,p,h⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp hd).bound pr)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min p (by norm_num : (0:ℝ) < 1/2))
  refine ⟨x,hx,(lt_min_iff.mp hx').2,?_⟩
  have a := h (y := (x:ℂ)) (by rw [dist_zero_right,Complex.norm_of_nonneg hx.le]; exact (lt_min_iff.mp hx').1)
  simpa only [zero_add,smul_eq_mul,Complex.norm_of_nonneg hx.le] using a

include hb in
theorem deriv_nonpos {d : ℝ} (hd : HasDerivAt f (d:ℂ) 0) (e : f 0 = 1) :
    d ≤ 0 := by
  by_contra! p
  obtain ⟨x,hx,k,a⟩ := small_step hd (half_pos p)
  rw [e] at a
  have b := (le_abs_self _).trans ((abs_re_le_norm _).trans (by
    rw [norm_neg]
    exact a : ‖-(f x-1-x*d)‖ ≤ d/2*x))
  rw [neg_re,sub_re,sub_re,one_re,← ofReal_mul,ofReal_re] at b
  have g := (re_le_norm (f x)).trans (hb x (by rw [ofReal_re]; constructor <;> linarith))
  nlinarith

theorem disk_den {a z : ℂ} (p : ‖a‖ < 1) (q : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  have k : ‖conj a * z‖ < 1 := by
    rw [norm_mul,norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) q).trans_lt p
  exact sub_ne_zero.mpr fun e => by rw [← e,norm_one] at k; exact lt_irrefl _ k

theorem disk_map {a z : ℂ} (p : ‖a‖ < 1) (q : ‖z‖ ≤ 1) :
    ‖(z-a)/(1-conj a*z)‖ ≤ 1 := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (disk_den p q)),one_mul,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_sub,normSq_sub,
    normSq_one,map_mul,normSq_conj,one_mul,conj_re,
    mul_comm (conj a) z]
  nlinarith [mul_nonneg (sub_nonneg.mpr (show normSq a ≤ 1 by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]))
    (sub_nonneg.mpr (show normSq z ≤ 1 by
      rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]))]

include hf hb in
theorem end_of_flat (h : ‖f 0‖ = 1) (hd : HasDerivAt f 0 0) :
    f 1 = f 0 := by
  let a := f c
  have p : ‖a‖ ≤ 1 := hb _ (by rw [ofReal_re]; norm_num)
  rcases p.eq_or_lt with k | k
  · have e := Complex.eqOn_closedBall_of_isMaxOn_norm (z := c) (r := 1/2) hf.diff.diffContOnCl
      (fun _ hz => (hb _ (disk_subset hz)).trans_eq k.symm)
    have x := end_mem
    rw [closure_ball _ (by norm_num : (1:ℝ)/2 ≠ 0)] at x
    exact (e x).trans (e (by rw [mem_closedBall,dist_zero_left,Complex.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 1/2)])).symm
  let g := fun z => (f z-a)/(1-conj a*f z)
  have gc : g c = 0 := by simp [g,a]
  have b := hb 0 (by simp)
  have r : ‖g 0‖ = 1 := by
    unfold g
    rw [norm_div,div_eq_iff (norm_pos_iff.mpr (disk_den k b)).ne',one_mul,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,← normSq_eq_norm_sq,
      normSq_sub,normSq_sub,normSq_one,map_mul,normSq_conj,one_mul,conj_re,
      mul_comm (conj a) (f 0),normSq_eq_norm_sq,h,one_pow,mul_one,add_comm]
  have u : HasDerivAt g 0 0 := by
    have t := (hd.sub_const a).div ((hd.const_mul (conj a)).const_sub 1) (disk_den k b)
    simpa only [zero_mul,mul_zero,neg_zero,sub_zero,zero_div] using! t
  have v : DifferentiableOn ℂ g U :=
    (hf.diff.sub_const _).differentiableOn.div
      ((hf.diff.const_mul _).const_sub _).differentiableOn
      (fun z hz => disk_den k (hb z (disk_subset hz)))
  have m : Set.MapsTo g U (closedBall (g c) 1) := by
    rw [gc]
    exact fun z hz => mem_closedBall_zero_iff.mpr (disk_map k (hb z (disk_subset hz)))
  obtain ⟨x,hx,l,s⟩ := small_step u (by norm_num : (0:ℝ) < 1)
  have t := Complex.dist_le_div_mul_dist_of_mapsTo_ball v m (disk_mem ⟨hx,by linarith⟩)
  rw [gc,dist_zero_right,dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr l)] at t
  rw [mul_zero,sub_zero,one_mul, norm_sub_rev] at s
  have j := (norm_sub_norm_le _ _).trans s
  linarith

end CatLib.StripRegular
