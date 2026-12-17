/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:16:03 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.ArithmeticCheck
public import CatLib.Models.WZW.ExceptionalFour.SpinCheck
public import CatLib.Models.WZW.ExceptionalFour.Reconstruction

/-! # The Clifford relation in every basis of the vector paths -/

@[expose] public section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- The same six involutions work for every choice of splitting maps
on the intermediate simple objects. -/
theorem spin_exists :
    ∃ S : Path → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, S i * S i = 1) ∧
      ∀ (A : Annulus) a i j l t, ∑ k, ((S i * S k) l t + (S k * S j) l t) *
        (A.C a i k * A.Ci a k j) = 0 :=
  ⟨Coef.S, Coef.square, fun A => A.spin_check Coef.arithmetic Coef.checks⟩

end CatLib.WZW.ExceptionalFour
