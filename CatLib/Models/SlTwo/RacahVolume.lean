/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:02:20 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFrame
public import CatLib.Models.SlTwo.RacahFactorial
public import CatLib.Models.SlTwo.RacahFundamentalBasic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Normalizing the two-term Racah recurrence

The sixteen differences of a frame supply the factorials in its volume.
Shifting two of those differences gives a common factor for the three
square roots in the fundamental pentagon. The comparison uses products
throughout, so it also applies when a quantum number vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

theorem fac_nonneg (k : ℕ) (n : ℤ) : 0 ≤ fac k n := by
  unfold fac
  by_cases h : n.toNat ≤ k+1
  · exact (qFactorial_pos k _ h).le
  · rw [qFactorial_eq_zero k _ (by omega)]

theorem fac_step (k : ℕ) (n : ℤ) (hn : 1 ≤ n) :
    fac k n = fac k (n-1) * bracket k n := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = (j:ℤ)+1 := ⟨(n-1).toNat, by omega⟩
  rw [← Int.natCast_succ, bracket_nat]
  simp [fac, qFactorial, Finset.prod_range_succ]

theorem bracket_pos_of_range {k : ℕ} {n : ℤ} (h : 1 ≤ n ∧ n ≤ k+1) :
    0 < bracket k n := by
  rw [← Int.toNat_of_nonneg (show 0 ≤ n by omega), bracket_nat]
  exact qNumber_pos k _ (by omega) (by omega)

namespace Frame
variable (w : Frame) (k : ℕ)

/-- The product `∏ᵢ ∏ⱼ [qⱼ−pᵢ]!` for a frame. -/
def vol : ℝ := volume k w.i w.j w.r w.s w.l w.m w.u w.v

/-- The common factorial product in the three terms, with `[v-r]!` replaced
by `[v-r+1]!` and `[u-s]!` by `[u-s-1]!`. -/
def mass : ℝ :=
  block k w.i w.l w.m w.u w.v * block k w.j w.l w.m w.u w.v *
  (fac k (w.l-w.r) * fac k (w.m-w.r) * fac k (w.u-w.r) * fac k (w.v-w.r+1)) *
  (fac k (w.l-w.s) * fac k (w.m-w.s) * fac k (w.u-w.s-1) * fac k (w.v-w.s))

theorem vol_nonneg : 0 ≤ w.vol k := by
  unfold vol volume block
  repeat' first | apply mul_nonneg | apply fac_nonneg

theorem vol_mul_T (hm : 1 ≤ w.u-w.s) (ht : 1 ≤ w.v-w.r+1) :
    w.vol k * w.T k = w.mass k * w.M k := by
  unfold vol volume mass block T M
  rw [fac_step k _ hm, fac_step k _ ht, add_sub_cancel_right]
  ac_rfl

theorem down_vol_mul_P (hl : 1 ≤ w.l-w.r+1) (hm : 1 ≤ w.m-w.r+1)
    (hi : 1 ≤ w.u-w.i) (hj : 1 ≤ w.u-w.j) :
    w.down.vol k * w.P k = w.mass k * w.U k := by
  simp only [vol, volume, block, mass, down, P, U, sub_add_cancel,
    show ∀ a b : ℤ, a-(b-1) = a-b+1 by intros; omega,
    show ∀ a b : ℤ, a-1-b = a-b-1 by intros; omega]
  rw [fac_step k _ hl, fac_step k _ hm, fac_step k _ hi, fac_step k _ hj,
    add_sub_cancel_right, add_sub_cancel_right]
  ac_rfl

theorem up_vol_mul_Q (hi : 1 ≤ w.v-w.i+1) (hj : 1 ≤ w.v-w.j+1)
    (hl : 1 ≤ w.l-w.s) (hm : 1 ≤ w.m-w.s) :
    w.up.vol k * w.Q k = w.mass k * w.V k := by
  simp only [vol, volume, block, mass, up, Q, V, sub_add_cancel,
    show ∀ a b : ℤ, a-(b+1) = a-b-1 by intros; omega,
    show ∀ a b : ℤ, a+1-b = a-b+1 by intros; omega]
  rw [fac_step k _ hi, fac_step k _ hj, fac_step k _ hl, fac_step k _ hm,
    add_sub_cancel_right, add_sub_cancel_right]
  ac_rfl

/-- Translating all bounds by one preserves all differences. -/
def shift : Frame := ⟨w.i+1,w.j+1,w.r+1,w.s+1,w.l+1,w.m+1,w.u+1,w.v+1⟩

@[simp] theorem shift_vol : w.shift.vol k = w.vol k := by
  simp only [vol, volume, block, shift, add_sub_add_right_eq_sub]

@[simp] theorem shift_sum : w.shift.sum k = -w.sum k :=
  series_succ k _ _ _ _ _ _ _ _

@[simp] theorem orient_vol (p z : Bool) : (w.orient p z).vol k = w.vol k := by
  cases p <;> cases z <;> simp only [vol, volume, block, orient] <;> ac_rfl

@[simp] theorem orient_sum (p z : Bool) : (w.orient p z).sum k = w.sum k := by
  cases p <;> cases z <;> unfold sum series <;> apply finsum_congr <;> intro n <;>
    simp only [kernel, orient] <;> ac_rfl

end Frame
end CatLib.SlTwo.Racah
