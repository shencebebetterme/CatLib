/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:06:54 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGLetterBounds
public import CatLib.Modular.WZW.ClosedTwist

/-! # The change of the G₂ twist along a positive short root

The common squared length 2/3 contributes one power of the primitive
phase. The remaining factor is the short-root letter at the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem casimir_shift {k l : ℕ} (a : Weight .G₂ k) (x : Weight .G₂ l) (i : Fin 3)
    (h : x.degree = a.degree + eps i) :
    x.casimir = a.casimir + 2 * (position a.val i + 1 : ℝ) / 3 := by
  have he (j : Fin 2) : (x.val j : ℝ) = (a.val j : ℝ) + eps i j := by
    have e := congrArg (Int.cast (R := ℝ)) (congrFun h j)
    simpa [Weight.degree] using e
  rw [Weight.casimir_G₂,Weight.casimir_G₂,he 0,he 1]
  fin_cases i <;> simp [eps,position] <;> ring

theorem twist_shift (k : ℕ) (a : Weight .G₂ k) (x : Weight .G₂ (k+1)) (i : Fin 3)
    (h : x.degree = a.degree + eps i) :
    closedTwist k x = a.twist * (v k * letter k a.val i) := by
  rw [closedTwist,Weight.twist,casimir_shift a x i h,letter_eq,v,← Complex.exp_nat_mul,
    ← Complex.exp_add,← Complex.exp_add,shiftedLevel]
  congr 1
  push_cast
  rw [← div_div]
  ring

end CatLib.WZW.TypeG
