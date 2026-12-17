/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:12:51 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.CrossingData

/-! # Verification of the Clifford relation in the finite path tables -/

@[expose] public section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Coef

def test (a : Target) (i j : Path) (l t : Fin 2) :=
  (total fun k => factor i j k l t * (h a i k * (m a k j * h a k j))).vanishes

private theorem table :
    ∀ a i j l t, active a i → active a j → test a i j l t = true := by
  decide +kernel

theorem checks : SpinCheck H S := by
  intro a i j l t hi hj
  simpa only [total_val,mul,factor_val,eval_m,H,Matrix.of_apply]
    using of_vanishes (table a i j l t hi hj)

end Coef
end CatLib.WZW.ExceptionalFour
