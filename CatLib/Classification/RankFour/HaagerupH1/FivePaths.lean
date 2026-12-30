/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:57:29 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.UnitPaths
public import CatLib.Classification.RankFour.HaagerupH1.Exponents

/-! # Evaluating the five-step invariant on the trivalent vertex -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


namespace Cells.Coordinates
variable {p : Parameter} {M : Cells p} {t s : ℂ} (H : Coordinates M t s) (F : Flat M)
include H

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem path31013 : F.P 3 1 0 1 3 = 1/(p.c*t^4) := by
  have h := F.move 1 3 1 0 1 3 3 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step11,M.step00,M.step03,M.step33,M.step30,M.absent 1 1 3 3 (by decide),
    M.absent 2 1 3 3 (by decide),zero_mul,mul_zero,zero_add,add_zero] at h
  rw [← h]
  simp only [Cells.D,M.rotate 1 3 0 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 3 1 3 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 1 1 0 (by decide) (by decide) (by decide) (by decide),H.s1031,H.root,H.s3133,
    H.s1331,H.next,H.path10133 F,H.path13133 F,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]
  simp only [Parameter.c]
  grind only [p.sq]

theorem path33101 : F.P 3 3 1 0 1 = t^4/p.c := by
  have h := F.move 1 3 3 1 0 1 3 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step13,M.step31,M.step30,M.step11] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 3 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 1 1 0 (by decide) (by decide) (by decide) (by decide),
    M.rotate 1 3 0 1 (by decide) (by decide) (by decide) (by decide),H.loop,H.next,H.s1001,
    H.s1031,H.s3113,H.path13310 F,H.path13313 F,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]
  simp only [Parameter.c]
  grind only [p.sq]

theorem path33131 : F.P 3 3 1 3 1 = -(t^4/p.c) := by
  have h := F.move 1 3 3 1 3 1 3 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step13,M.step31,M.step33,M.step11,M.step21] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 3 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 2 1 3 (by decide) (by decide) (by decide) (by decide),
    M.rotate 2 3 3 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 3 1 3 (by decide) (by decide) (by decide) (by decide),H.loop,H.s3113,H.s1031,
    H.next,H.s1331,H.s3123,H.third,H.s3133,H.path13310 F,H.path13313 F,H.path13323 F,
    H.path13333 F,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]
  simp only [Parameter.weight,Parameter.c]
  grind only [p.sq]

theorem path33132 : F.P 3 3 1 3 2 = t^4*(1-p.weight (s^2))/p.c := by
  have h := F.move 1 3 3 1 3 2 3 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step13,M.step31,M.step33,M.step12,M.step22,M.step32,M.absent 2 1 2 3 (by decide),zero_mul,
    mul_zero,zero_add] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 3 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 2 1 3 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 3 1 3 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 3 3 2 (by decide) (by decide) (by decide) (by decide),H.loop,H.s3113,H.third,
    H.s3123,H.s2332,H.s3133,H.s2333,H.path13313 F,H.path13323 F,H.path13333 F,Parameter.d,
    Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]
  simp only [Parameter.weight,Parameter.b,Parameter.c]
  grind only [p.sq]

theorem path33133 : F.P 3 3 1 3 3 = t^4*p.weight (s^2)/p.c := by
  have h := F.move 1 3 3 1 3 3 3 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step13,M.step31,M.step33,M.step23,M.absent 2 1 3 3 (by decide),M.absent 1 1 3 3 (by decide),
    zero_mul,mul_zero,zero_add,add_zero] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 3 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 2 1 3 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 3 1 3 (by decide) (by decide) (by decide) (by decide),H.loop,H.s3113,H.s3133,
    H.s3123,H.s2333,H.center,H.path13313 F,H.path13323 F,H.path13333 F,Parameter.d,
    Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]
  simp only [Parameter.weight,Parameter.b,Parameter.c]
  grind only [p.sq]

include F in
theorem cubic_path : 0 = t^5*(1-s^3)/(p.a*p.c) := by
  have h := F.move 3 3 1 0 1 3 2 (by decide) (by decide)
  rw [M.step_eq,ite_eq_right (by decide : (3 : Vertex) ≠ 2)] at h
  simp only [M.step31,M.step30,M.step11,M.step03,M.step33] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 3 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 1 1 0 (by decide) (by decide) (by decide) (by decide),
    M.rotate 1 3 0 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 2 1 3 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 3 1 3 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 3 3 2 (by decide) (by decide) (by decide) (by decide),H.loop,H.next,H.s1001,
    H.third,H.s1031,H.s3113,H.s3123,H.s2332,H.s3133,H.s2333,H.path33101 F,H.path33131 F,
    H.path33132 F,H.path33133 F,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]
  simp only [Parameter.weight,Parameter.b,Parameter.c]
  grind only [p.sq]

theorem fifth_path : F.P 3 1 0 1 3 = t^6*(1+(s^3-1)/p.a)/p.c := by
  have h := F.move 3 3 1 0 1 3 3 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step31,M.step30,M.step11,M.step03,M.step33] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 3 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 1 1 0 (by decide) (by decide) (by decide) (by decide),
    M.rotate 1 3 0 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 2 1 3 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 3 1 3 (by decide) (by decide) (by decide) (by decide),H.loop,H.next,H.s1001,
    H.s1031,H.s3113,H.s3123,H.s2333,H.s3133,H.center,H.path33101 F,H.path33131 F,
    H.path33132 F,H.path33133 F,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]
  simp only [Parameter.weight,Parameter.b,Parameter.c]
  grind only [p.sq]

include F in
/-- Flatness eliminates every nontrivial phase in the normalized
coordinates, leaving only a choice of sign for the loop edge. -/
theorem normalized : t^2 = 1 ∧ s = 1 := by
  have v := H.cubic_path F
  field_simp [p.a_ne,p.c_ne,H.ne] at v
  rw [zero_mul,zero_mul] at v
  have hs : s^3 = 1 := by
    have g := (mul_eq_zero.mp v.symm).resolve_left (pow_ne_zero 5 H.ne)
    linear_combination -g
  have j := H.fifth_path F
  rw [H.path31013 F,hs,sub_self,zero_div,add_zero,mul_one] at j
  field_simp [p.c_ne,H.ne] at j
  exact H.determined hs j.symm

end Cells.Coordinates

end CatLib.RankFour.HaagerupH1
