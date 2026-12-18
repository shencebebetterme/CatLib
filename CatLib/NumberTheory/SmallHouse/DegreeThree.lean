/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:39:04 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Quadratic
public import CatLib.NumberTheory.SmallHouse.CubicRoots
public import CatLib.NumberTheory.SmallHouse.CubicOrbit

/-! # The five small dimensions through cubic squared degree -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem real_lift {n : ℕ} {d : ℝ} (pos : 0 < n) (hx : (d:ℂ) ∈ R n)
    (maximal : ∀ σ : Aut, ‖σ (d : ℂ)‖ ≤ d) (lo : 2 < d) (hi : d^2 ≤ 11/2)
    {x : ℂ} (σ : Aut) (e : x^2 = σ (d : ℂ)^2) :
    ∃ y : ℝ, (y:ℂ) = x ∧ 0 < y^2 ∧ y^2 ≤ 11/2 := by
  have hp : 0 < ‖σ (d : ℂ)‖ :=
    norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr (Complex.ofReal_ne_zero.mpr (by linarith)))
  have hu := (pow_le_pow_left₀ hp.le (maximal σ) 2).trans hi
  have eq : (‖σ (d:ℂ)‖ : ℂ)^2 = x^2 := by
    rw [e,← Complex.ofReal_pow,norm_sq_cast pos hx]
    simp [pow_two]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with p|p
  · exact ⟨_,p,by positivity,hu⟩
  · exact ⟨-‖σ (d:ℂ)‖,by rw [Complex.ofReal_neg,p,neg_neg],by rw [neg_sq]; positivity,
      by rw [neg_sq]; exact hu⟩

/-- When the square has degree three the conclusion holds up to √(11/2). -/
theorem cubic {d : ℝ} (h : IsCyclotomicInteger (d : ℂ))
    (maximal : ∀ σ : Aut, ‖σ (d : ℂ)‖ ≤ d) (lo : 2 < d) (hi : d^2 ≤ 11/2)
    (deg : (minpoly ℤ ((d : ℂ)^2)).natDegree = 3) :
    d = 1 + 2 * Real.cos (2 * Real.pi/7) := by
  obtain ⟨n,pos,hx⟩ := conductor h
  obtain ⟨τ,y,z,a,b,c,k,D,hy,hz,ha,hb,hc,hk,hD,nd⟩ := Cubic.integers pos hx deg
  obtain ⟨v,rfl,vp,vs⟩ := real_lift pos hx maximal lo hi τ hy
  obtain ⟨w,rfl,wp,ws⟩ := real_lift pos hx maximal lo hi (τ.trans τ) hz
  apply Cubic.seventh lo
  refine Cubic.unique (a := a) (b := b) (c := c) (k := k) (by nlinarith) vp wp hi vs ws
    ?_ ?_ ?_ ?_ ?_ nd
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hc
  · exact_mod_cast hk
  · exact_mod_cast hD

/-- The five exceptional dimensions of Calegari–Morrison–Snyder. -/
def Exceptional (d : ℝ) : Prop := RadicalValue d ∨ d = 1 + 2 * Real.cos (2 * Real.pi/7)

theorem degree_three {d : ℝ} (h : IsCyclotomicInteger (d : ℂ))
    (maximal : ∀ σ : Aut, ‖σ (d : ℂ)‖ ≤ d) (lo : 2 < d) (hi : d ≤ 76/33)
    (deg : (minpoly ℤ ((d : ℂ)^2)).natDegree ≤ 3) : Exceptional d := by
  rcases deg.eq_or_lt with e|l
  · exact .inr (cubic h maximal lo (by nlinarith) e)
  · exact .inl (quadratic h maximal lo hi (by omega))

end CatLib.CyclotomicMean
