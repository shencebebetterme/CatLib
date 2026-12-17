/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:08:00 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahPentagonPaths
public import CatLib.Models.SlTwo.RacahRanges
public import CatLib.Models.SlTwo.RacahPentagonFactors
import Mathlib.Tactic.Ring

/-! # The two-factor side of the fundamental pentagon

The coefficient `F(a,b,z;e)[x,t]` uses the unshifted frame. The fourth
matrix is fundamental, so multiplying the two yields `M dₜ` times the
common factor and the symmetric series.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

/-- Common sign and magnitude of the three normalized terms. -/
def prefactor (k : ℕ) (a b c e x p z t : Weight k) : ℝ :=
  let b₀ := base k a.val b.val z.val e.val x.val t.val
  let w := frame k a b c e x p z t
  sign4 e p c z * (-1 : ℝ)^b₀.m *
    w.common k (qdim k x) (qdim k c) (qdim k e) (qdim k t)

variable {k : ℕ} {a b c e x p z t : Weight k}
  (hk : 1 ≤ k) (hab : (channels k).allows a b x) (hxc : (channels k).allows x c p)
  (hpe : (channels k).allows p ⟨1, Nat.lt_succ_of_le hk⟩ e) (hcz : (channels k).allows c ⟨1, Nat.lt_succ_of_le hk⟩ z)
  (hbz : (channels k).allows b z t) (hat : (channels k).allows a t e)

include hab hxc hpe hcz hbz hat

/-- The opposite path of the pentagon, including a forbidden `x ⊗ z → e`. -/
theorem center_product :
    let w := frame k a b c e x p z t
    racahF k x c ⟨1, Nat.lt_succ_of_le hk⟩ e p z * racahF k a b z e x t =
      ((prefactor k a b c e x p z t * (w.M k * qdim k t * w.sum k) : ℝ) : ℂ) := by
  intro w
  let b₀ := base k a.val b.val z.val e.val x.val t.val
  have hs : b₀.sum k = w.sum k := (Frame.orient_sum _ _ _ _).symm
  by_cases hn : w.sum k = 0
  · rw [matrix_zero_of_sum_zero (hs.trans hn), hn, mul_zero, mul_zero, mul_zero,
      Complex.ofReal_zero]
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := path_parities hk hab hxc hcz hbz hat
  have hxz := (base_allows (a := a) (b := b) (c := z) (d := e) (x := x) (y := t)
    (hs.symm ▸ hn) h₁ h₂ h₃ h₄).2.1
  have hnorm : b₀.normal k (qdim k x) (qdim k t) = w.normal k (qdim k x) (qdim k t) := by
    simp only [w, b₀, frame, Frame.normal, Frame.orient_vol]
  have hrad := Frame.normal_center (qdim_pos k x) (qdim_pos k c) (qdim_pos k e) (qdim_pos k t)
    (frame_ranges hk hab hxc hpe hcz hbz hat).1 hn
  rw [fourth_eq hk hab hxc hpe hcz hbz hat hxz, matrix_eq_normal hab hxz hbz hat,
    ← Complex.ofReal_mul, hs, hnorm]
  unfold prefactor
  dsimp only
  rw [show frame k a b c e x p z t = w from rfl, ← mul_assoc _ (w.M k * qdim k t),
    mul_assoc (sign4 _ _ _ _ * _), ← hrad]
  congr 1
  ring

end CatLib.SlTwo.Racah
