/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:38:56 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDPhase
public import CatLib.Modular.WZW.TypeDColumn

/-! # Orthogonal exterior labels and their omitted reciprocal pair

The shifted coordinates of an integral column contain n of the positions
from 0 through n. The two columns of size n differ by reversing the last
coordinate, hence have the same Laurent elementary values.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 4 ≤ n) {k : ℕ} (hk : 2 ≤ k)
local notation "T" => DynkinType.D n hn
local notation "J" => Fin (n+1)
local notation "B" => exterior hn hk
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false

theorem position_exterior (r : ℕ) (hr : r ≤ n) (j : Fin n) :
    position hn ((B) r).val j = 2*((n-1-j.val + if j.val < r then 1 else 0 : ℕ) : ℤ) := by
  refine doubled_ext hn (fun i => (exteriorLabel r i : ℤ) + 1)
    (fun i => 2*((n-1-i.val + if i.val < r then 1 else 0 : ℕ) : ℤ)) ?_ ?_ j
  · intro i l he
    simp only [exteriorLabel]
    split_ifs <;> omega
  have := spinNode_true hn
  have := spinNode_false hn
  simp only [exteriorLabel]
  split_ifs <;> omega

theorem position_opposite (j : Fin n) :
    position hn (opposite hn hk).val j =
      if j = (U) then -2 else 2*((n-j.val : ℕ) : ℤ) := by
  refine doubled_ext hn (fun i => ((Pi.single (V) 2 : Fin n → ℕ) i : ℤ) + 1)
    (fun i => if i = (U) then -2 else 2*((n-i.val : ℕ) : ℤ)) ?_ ?_ j
  · intro i l he
    have := spinNode_true hn
    have := spinNode_false hn
    simp only [Pi.single_apply]
    split_ifs <;> omega
  have := spinNode_true hn
  have := spinNode_false hn
  simp only [Pi.single_apply]
  split_ifs <;> omega

variable (p : ℕ)

theorem letter_exterior (r : ℕ) (hr : r ≤ n) (i : Fin n) :
    letter hn p ((B) r).val i = v hn p ^ (n-1-i.val + if i.val < r then 1 else 0) := by
  rw [letter_eq,position_exterior hn hk r hr,zpow_mul,zpow_natCast,
    show halfStep hn p ^ (2 : ℤ) = v hn p by simpa using halfStep_sq hn p]

theorem y_opposite (i : Fin n) :
    y hn p (opposite hn hk).val i = y hn p ((B) n).val i := by
  rw [y_eq_iff,letter_eq,letter_eq,position_exterior hn hk n le_rfl,position_opposite hn hk i]
  by_cases he : i = (U)
  · right
    rw [← zpow_add₀ (halfStep_ne_zero hn p), ite_eq_left he]
    have := spinNode_true hn
    rw [show -2 + 2*((n-1-i.val + if i.val < n then 1 else 0 : ℕ) : ℤ) = 0 by
      split <;> omega, zpow_zero]
  left
  rw [ite_eq_right he]
  congr 1
  split <;> omega

end CatLib.WZW.TypeD
