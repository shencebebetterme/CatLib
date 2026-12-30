/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:16:30 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.Basic
public import CatLib.Classification.RankFour.IzumiXu.Double.Balanced

/-! # The eight residual coordinates of any solution -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Positioned
open Ninth Basic
variable {R : Data} {η : ℂ} (h : Positioned R .basic η)
include h

theorem balance : Balance (vac R)⁻¹ (zeta R)
    (point R 2) (point R 5) (point R 14) (point R 18)
    (point R 19) (point R 21) (point R 22) (point R 30) := by
  have p : point R 0 = 1 := rfl
  have r : point R 1 = (vac R)⁻¹ := rfl
  constructor
  · have w := Basic.squareEq h
    norm_num [Basic.square,Row.dot,product,value,ground,const,p,r] at w
    linear_combination w
  · have w := Basic.leftEq h
    norm_num [Basic.left,Row.dot,product,value,ground,const,p,r] at w
    linear_combination w
  · have w := Basic.rightEq h
    norm_num [Basic.right,Row.dot,product,value,ground,const,p,r] at w
    linear_combination w
  · have w := Basic.traceEq h
    norm_num [Basic.trace,Row.dot,product,value,ground,const,p,r] at w
    linear_combination w
  · have w := Basic.upperEq h
    norm_num [Basic.upper,Row.dot,product,value,ground,const,p,r] at w
    linear_combination w
  · have w := Basic.lowerEq h
    norm_num [Basic.lower,Row.dot,product,value,ground,const,p,r] at w
    linear_combination w
  · have w := Basic.middleEq h
    norm_num [Basic.middle,Row.dot,product,value,ground,const,p,r] at w
    linear_combination w
  · have w := Basic.outerEq h
    norm_num [Basic.outer,Row.dot,product,value,ground,const,p,r] at w
    linear_combination w

theorem balanced : Balanced (vac R)⁻¹ (zeta R)
    (point R 2) (point R 5) (point R 14) (point R 18)
    (point R 19) (point R 21) (point R 22) (point R 30) := by
  apply h.balance.rigid _ h.cubic
  rw [h.inverse_square]
  simp [Choice.basic,Choice.sign]

end Positioned

end CatLib.IzumiXu.Classification.Double
