/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:47:50 +08:00
-/
module

public import CatLib.Models.SlTwo.Racah
import Mathlib.Tactic.Ring

/-! # Quantum numbers in the fundamental Racah matrix

With `p = (a+b+d+1)/2`, the neighbors `x = d±1` and `y = b±1`
give a two-by-two matrix. The diagonal and off-diagonal squares add
to one by the quantum integer identity `[s+t][s+r] = [t][r] + [s][s+t+r]`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

@[simp] theorem qNumber_zero (k : ℕ) : qNumber k 0 = 0 := by simp [qNumber]

@[simp] theorem qNumber_one (k : ℕ) : qNumber k 1 = 1 :=
  (qNumber_succ k (0 : Weight k)).trans (qdim_zero k)

@[simp] theorem qNumber_level_add_two (k : ℕ) : qNumber k (k+2) = 0 := by
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  unfold qNumber
  rw [Nat.cast_add, Nat.cast_ofNat, mul_div_cancel_right₀ _ hk, Real.sin_pi, zero_div]

theorem qNumber_pos (k n : ℕ) (h : 0 < n) (hn : n ≤ k+1) : 0 < qNumber k n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [qNumber_succ k (⟨n, by omega⟩ : Weight k)]
    exact qdim_pos k _

theorem qNumber_nonneg (k n : ℕ) (hn : n ≤ k+2) : 0 ≤ qNumber k n := by
  by_cases h : n = k+2
  · simp [h]
  by_cases h' : n = 0
  · simp [h']
  exact (qNumber_pos k n (by omega) (by omega)).le

/-- Quantum addition `[s+t][s+r] = [t][r] + [s][s+t+r]`. -/
theorem qNumber_add_mul_add (k s t r : ℕ) :
    qNumber k (s+t) * qNumber k (s+r) =
      qNumber k t * qNumber k r + qNumber k s * qNumber k (s+t+r) := by
  have trig (x y z : ℝ) : Real.sin (x+y) * Real.sin (x+z) =
      Real.sin y * Real.sin z + Real.sin x * Real.sin (x+y+z) := by
    have h : Real.sin y = Real.sin (x+y) * Real.cos x - Real.cos (x+y) * Real.sin x := by
      rw [← Real.sin_sub, add_sub_cancel_left]
    rw [Real.sin_add x z, Real.sin_add (x+y) z, h]
    ring
  simp only [qNumber, div_mul_div_comm, Nat.cast_add, mul_add, add_div]
  rw [trig]
  ring

namespace Racah

/-- The common absolute value of the diagonal entries, with `x,y` both
above or both below their central weights. -/
def fundamentalDiagonal (k a b d : ℕ) : ℝ :=
  let p := (a+b+d+1)/2
  Real.sqrt (qNumber k (p-b) * qNumber k (p-d) / (qNumber k (b+1)*qNumber k (d+1)))

/-- The common off-diagonal entry, with `x,y` on opposite sides. -/
def fundamentalOff (k a b d : ℕ) : ℝ :=
  let p := (a+b+d+1)/2
  Real.sqrt (qNumber k (p-a) * qNumber k (p+1) / (qNumber k (b+1)*qNumber k (d+1)))

/-- The real two-by-two formula `[[-D,O],[O,D]]` in increasing neighbor
order on both axes, viewed over `ℂ`. It is used only on allowed paths. -/
def fundamentalEntry (k a b d x y : ℕ) : ℂ :=
  let diag : ℂ := fundamentalDiagonal k a b d
  let off : ℂ := fundamentalOff k a b d
  if x < d then (if y < b then -diag else off) else (if y < b then off else diag)

end Racah
end CatLib.SlTwo
