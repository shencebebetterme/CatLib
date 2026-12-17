/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:15:08 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Five
public import CatLib.Modular.WZW.TypeE8CriticalFactors

/-! # Verified E₈ minors for the critical row -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8.Critical
open CyclotomicCheck
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

def data : Five where
  source := ![1,0,0,0,0,0,0,1]
  idx := ![0,1,23,27,59]
  num := [15,21,30]
  den := [7,19,26]
  extra := 7

theorem valid : data.Valid := by constructor <;> decide +kernel

theorem regular {N : ℕ} {q : ℂ} (hn : 34 ≤ N) (h : IsPrimitiveRoot q N) :
    data.Regular q := by
  have hp : 0 < N := by omega
  constructor
  · refine factor_ne hp h (1) 20 [2,2,4,6,7,10,12,14] [3]
      _ _ (part0_ne hp h) (by decide) ?_ (by decide +kernel)
    exact fun m hm => (show ∀ x ∈ ([2,2,4,6,7,10,12,14] : List ℕ),
        0 < x ∧ x < 34 by decide) m hm |>.imp_right (fun h => h.trans_le hn)
  · refine factor_ne hp h (1) 12 [2,2,2,5,7,10,12,12,22] [1,1]
      _ _ (part1_ne hp h) (by decide) ?_ (by decide +kernel)
    exact fun m hm => (show ∀ x ∈ ([2,2,2,5,7,10,12,12,22] : List ℕ),
        0 < x ∧ x < 34 by decide) m hm |>.imp_right (fun h => h.trans_le hn)
  · refine factor_ne hp h (1) 19 [2,2,2,2,5,6,7,7,8,10,12] [1]
      _ _ (part2_ne hp h) (by decide) ?_ (by decide +kernel)
    exact fun m hm => (show ∀ x ∈ ([2,2,2,2,5,6,7,7,8,10,12] : List ℕ),
        0 < x ∧ x < 34 by decide) m hm |>.imp_right (fun h => h.trans_le hn)

end CatLib.WZW.TypeE8.Critical
