/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:21:48 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Rules.Products

/-! # Opposite cyclic actions on the three large odd simples -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree.Rules
open CategoryTheory MonoidalCategory Limits FusionCenter GrothendieckRing Finset
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {V : Type 1} [Category.{0} V] [FusionCategory ℂ V]
variable [Fintype (SimpleClass V)]
namespace Cycle
variable {F : Frame V} (C : Cycle F)

theorem hx : q C.h * q F.x = q F.x := by
  rw [← C.square,mul_assoc,(C.fix F.x (.inl rfl)).1,(C.fix F.x (.inl rfl)).1]

theorem orbit (v) (hv : v ∈ F.s) (sv : fusionDualClass ℂ v = v) :
    ∃ w z, F.s = {v,w,z} ∧ q w = q C.g * q v ∧ q z = q C.h * q v := by
  obtain ⟨w,a,dw⟩ := left C.g v C.dg
  obtain ⟨z,b,dz⟩ := left C.h v C.dh
  have vv := (C.pair v hv sv).2.2
  have wv : q w * q v = q C.g + q F.x := by
    rw [← a,mul_assoc,vv,mul_add,mul_one,(C.fix F.x (.inl rfl)).1]
  have zv : q z * q v = q C.h + q F.x := by
    rw [← b,mul_assoc,vv,mul_add,mul_one,C.hx]
  have nw : v ≠ w := by
    intro e
    rw [← e,vv] at wv
    exact C.ng (add_right_cancel wv.symm)
  have nz : v ≠ z := by
    intro e
    rw [← e,vv] at zv
    exact C.nh (add_right_cancel zv.symm)
  have wz : w ≠ z := by
    intro e
    rw [← e,wv] at zv
    exact C.ne (add_right_cancel zv)
  refine ⟨w,z,Eq.symm (eq_of_subset_of_card_le ?_ ?_),a.symm,b.symm⟩
  · have dim := (F.column _ hv).2
    have hw := (F.dimensions w).2.2.2 (dw.trans dim)
    have hz := (F.dimensions z).2.2.2 (dz.trans dim)
    simp [insert_subset_iff,hv,hw,hz]
  · rw [F.card,card_eq_three.mpr ⟨v,w,z,nw,nz,wz,rfl⟩]

theorem rotate (v) (hv : v ∈ F.s) (sv : fusionDualClass ℂ v = v) :
    q v * q C.g = q C.h * q v := by
  obtain ⟨w,z,e,a,b⟩ := C.orbit v hv sv
  obtain ⟨l,t,dv⟩ := right C.g v C.dg
  have hl := (F.dimensions l).2.2.2 (dv.trans (F.column _ hv).2)
  rw [e] at hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with h|h|h
  · have u := congrArg (q v * ·) (t.trans (congrArg q h))
    rw [← mul_assoc,(C.pair v hv sv).2.2,add_mul,one_mul,(C.fix F.x (.inl rfl)).2] at u
    exact (C.ng (add_right_cancel u)).elim
  · have vg : Commute (q v) (q C.g) := (t.trans (congrArg q h)).trans a
    have gg := Commute.refl (q C.g)
    have hg : Commute (q C.h) (q C.g) := by rw [← C.square]; exact gg.mul_left gg
    exfalso
    apply C.not_self
    apply central_fixed F.p
    intro i
    change Commute (q i) (q C.g)
    rcases F.strata i with hi|hi|hi|hi
    · rw [C.eq] at hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · rw [qu]; exact Commute.one_left _
      · exact gg
      · exact hg
    · exact (C.fix i (.inl hi)).2.trans (C.fix i (.inl hi)).1.symm
    · exact (C.fix i (.inr hi)).2.trans (C.fix i (.inr hi)).1.symm
    · rw [e] at hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact vg
      · rw [a]; exact gg.mul_left vg
      · rw [b]; exact hg.mul_left vg
  · rw [t,h,b]

end Cycle

end CatLib.WZW.ExceptionalThree.Rules
