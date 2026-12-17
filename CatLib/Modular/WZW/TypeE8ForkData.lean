/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:15:08 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Five
public import CatLib.Modular.WZW.TypeE8ForkFactors

/-! # Verified E₈ minors for the fork row -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8.Fork
open CyclotomicCheck
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

def data : Five where
  source := ![1,1,0,0,0,0,0,0]
  idx := ![0,6,9,10,77]
  num := [1,11,12,21,23,27,28,34]
  den := [2,3,9,13,19,25,26,30]
  extra := 15

theorem valid : data.Valid := by constructor <;> decide +kernel

theorem regular {N : ℕ} {q : ℂ} (hn : 35 ≤ N) (h : IsPrimitiveRoot q N) :
    data.Regular q := by
  have hp : 0 < N := by omega
  constructor
  · refine factor_ne hp h (-1) 31 [1,2,3,5,7,8,10] []
      _ _ (part0_ne hp h) (by decide) ?_ (by decide +kernel)
    exact fun m hm => (show ∀ x ∈ ([1,2,3,5,7,8,10] : List ℕ),
        0 < x ∧ x < 35 by decide) m hm |>.imp_right (fun h => h.trans_le hn)
  · refine factor_ne hp h (-1) 13 [1,4,5,7,8,21,28] []
      _ _ (part1_ne hp h) (by decide) ?_ (by decide +kernel)
    exact fun m hm => (show ∀ x ∈ ([1,4,5,7,8,21,28] : List ℕ),
        0 < x ∧ x < 35 by decide) m hm |>.imp_right (fun h => h.trans_le hn)
  · refine factor_ne hp h (-1) 28 [1,1,1,1,2,3,3,4,5,7,8,10,18,21,28] []
      _ _ (part2_ne hp h) (by decide) ?_ (by decide +kernel)
    exact fun m hm => (show ∀ x ∈ ([1,1,1,1,2,3,3,4,5,7,8,10,18,21,28] : List ℕ),
        0 < x ∧ x < 35 by decide) m hm |>.imp_right (fun h => h.trans_le hn)

end CatLib.WZW.TypeE8.Fork
