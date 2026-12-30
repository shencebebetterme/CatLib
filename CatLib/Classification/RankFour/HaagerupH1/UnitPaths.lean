/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:56:42 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Trivalent
public import CatLib.Classification.RankFour.HaagerupH1.Transport

/-! # Evaluating the five-step invariant on the first two vertices -/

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

theorem path10133 : F.P 1 0 1 3 3 = 1/(p.a*t^2) := by
  have h := F.move 0 1 0 1 3 3 1 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step00,M.step11,M.step03,M.step13,M.step33,M.step23,M.absent 3 0 3 1 (by decide),
    M.absent 2 0 3 1 (by decide),zero_mul,mul_zero,zero_add,add_zero] at h
  rw [← h]
  simp only [Cells.D,M.rotate 1 3 0 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 3 1 3 (by decide) (by decide) (by decide) (by decide),H.root,H.s1031,H.s3133,
    F.root,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]

theorem path13133 : F.P 1 3 1 3 3 = -(1/(p.a*t^2)) := by
  have h := F.move 0 1 3 1 3 3 1 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step03,M.step11,M.step13,M.step33,M.step23,M.absent 3 0 3 1 (by decide),
    M.absent 2 0 3 1 (by decide),zero_mul,mul_zero,zero_add,add_zero] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 1 3 (by decide) (by decide) (by decide) (by decide),H.next,H.s1331,
    H.s3133,H.s1031,F.root,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]

theorem path13310 : F.P 1 3 3 1 0 = t^2/p.a := by
  have h := F.move 0 1 3 3 1 0 1 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step03,M.step13,M.step31,M.step30] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 3 1 (by decide) (by decide) (by decide) (by decide),
    M.rotate 3 1 1 0 (by decide) (by decide) (by decide) (by decide),H.next,H.loop,H.s1001,
    F.root,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]

theorem path13313 : F.P 1 3 3 1 3 = -(t^2/p.a) := by
  have h := F.move 0 1 3 3 1 3 1 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step03,M.step13,M.step31,M.step33,M.absent 2 0 3 1 (by decide),M.absent 3 0 3 1 (by decide),
    zero_mul,mul_zero,add_zero] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 3 1 (by decide) (by decide) (by decide) (by decide),H.next,H.loop,
    H.s3113,H.s1031,F.root,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]

theorem path13323 : F.P 1 3 3 2 3 = t^2*(1-p.weight s)/p.a := by
  have h := F.move 0 1 3 3 2 3 1 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step03,M.step13,M.step32,M.step23,M.step33,M.absent 2 0 3 1 (by decide),
    M.absent 3 0 3 1 (by decide),zero_mul,mul_zero,zero_add,add_zero] at h
  rw [← h]
  simp only [Cells.D,M.rotate 3 3 3 2 (by decide) (by decide) (by decide) (by decide),H.next,H.loop,
    H.s2333,H.s3123,H.s1031,F.root,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]

theorem path13333 : F.P 1 3 3 3 3 = t^2*p.weight s/p.a := by
  have h := F.move 0 1 3 3 3 3 1 (by decide) (by decide)
  rw [M.step_eq,ite_eq_left rfl] at h
  simp only [M.step03,M.step13,M.step33,M.step23,M.absent 3 0 3 1 (by decide),M.absent 2 0 3 1 (by decide),
    zero_mul,mul_zero,zero_add,add_zero] at h
  rw [← h]
  simp only [Cells.D,H.next,H.loop,H.center,H.s3133,H.s1031,F.root,Parameter.d,Matrix.cons_val]
  field_simp [p.a_ne,p.b_ne,p.c_ne,H.ne]

end Cells.Coordinates

end CatLib.RankFour.HaagerupH1
