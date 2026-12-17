/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:47:50 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBPhase

/-! # Orthogonal exterior labels and their omitted reciprocal pair

The shifted coordinates of an integral column are n of the consecutive
half-integers from 1/2 through n+1/2. The omitted position is n+1/2−r.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k)
local notation "T" => DynkinType.B n hn
local notation "J" => Fin (n+1)
local notation "B" => exterior hn hk
local notation "U" => spinNode hn

theorem position_exterior (r : ℕ) (hr : r ≤ n) (j : Fin n) :
    position hn ((B) r).val j = 2*((n-1-j.val + if j.val < r then 1 else 0 : ℕ) : ℤ) + 1 := by
  refine doubled_ext hn (fun i => (exteriorLabel r i : ℤ) + 1)
    (fun i => 2*((n-1-i.val + if i.val < r then 1 else 0 : ℕ) : ℤ) + 1) ?_ ?_ j
  · intro i l he
    simp only [exteriorLabel]
    split_ifs <;> omega
  have := spinNode_last hn
  simp only [exteriorLabel]
  split_ifs <;> omega

variable (p : ℕ)

theorem letter_exterior (r : ℕ) (hr : r ≤ n) (i : Fin n) :
    letter hn p ((B) r).val i =
      halfStep hn p ^ (2*(n-1-i.val + if i.val < r then 1 else 0) + 1) := by
  rw [letter_eq,position_exterior hn hk r hr, ← zpow_natCast]
  push_cast
  rfl

def missing (hn : 2 ≤ n) (k : ℕ) (s : J) : ℂ :=
  halfStep hn k ^ (2*(n-s.val)+1)

def missingCos (hn : 2 ≤ n) (k : ℕ) (s : J) : ℝ :=
  2 * Real.cos (↑(2*(n-s.val)+1 : ℕ) * Real.pi / ↑(2*(DynkinType.B n hn).shiftedLevel k))

end CatLib.WZW.TypeB
