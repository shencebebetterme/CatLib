/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:22:29 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Rules.Orbit

/-! # The full multiplication table of Appendix A, Proposition A.6.1 -/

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

theorem Frame.eight (F : Frame V) : Fintype.card (SimpleClass V) = 8 := by
  have e : univ.filter (fun i => ¬ F.γ.degree i = 1) = insert F.m F.s := by
    ext i
    simp [F.odd i]
  rw [← card_univ,← card_filter_add_card_filter_not (fun i => F.γ.degree i = 1),
    F.count,e,card_insert_of_notMem F.small,F.card]

/-- Every category with the center in A.5.1(i) has the eight simples and
multiplication rules in A.6.1. The label v denotes the paper's V. -/
theorem fusion_rules (p : Witt.Product ambient four (Witt.center ℂ V)) :
    Fintype.card (SimpleClass V) = 8 ∧
    ∃ g h x m v w z : SimpleClass V,
      let G := q g
      let X := q x
      let M := q m
      let Y := q v
      let T := Y + G * Y + G ^ 2 * Y
      univ = ({u V,g,h,x,m,v,w,z} : Finset (SimpleClass V)) ∧
      fusionDualClass ℂ v = v ∧ d x = δ ∧ d m = Real.sqrt 3 ∧ d v = r ∧
      q h = G ^ 2 ∧ q w = G * Y ∧ q z = G ^ 2 * Y ∧
      G ^ 3 = 1 ∧ G * X = X ∧ X * G = X ∧ X * X = 1 + G + G ^ 2 + 3 * X ∧
      G * M = M ∧ M * G = M ∧ Y * G = G ^ 2 * Y ∧
      X * M = T ∧ M * X = T ∧ X * Y = M + T ∧ Y * X = M + T ∧
      M * M = 1 + G + G ^ 2 ∧ M * Y = X ∧ Y * M = X ∧ Y * Y = 1 + X := by
  obtain ⟨F⟩ := frame p
  obtain ⟨C⟩ := F.cycle
  obtain ⟨v,hv,sv⟩ := F.self_dual
  obtain ⟨w,z,e,a,b⟩ := C.orbit v hv sv
  obtain ⟨mv,vm,vv⟩ := C.pair v hv sv
  obtain ⟨gx,xg⟩ := C.fix _ (.inl rfl)
  obtain ⟨gm,mg⟩ := C.fix _ (.inr rfl)
  have sq : q C.g ^ 2 = q C.h := by rw [pow_two,C.square]
  have cube : q C.g ^ 3 = 1 := by rw [pow_succ',sq,C.product]
  have mx : q F.m * q F.x = q v + q C.g * q v + q C.h * q v := by
    rw [← mv,← mul_assoc,C.mm,add_mul,add_mul,one_mul]
  have xm : q F.x * q F.m = q F.m * q F.x := by
    calc
      _ = (q F.m * q v) * q F.m := by rw [mv]
      _ = _ := by rw [mul_assoc,vm]
  refine ⟨F.eight,C.g,C.h,F.x,F.m,v,w,z,?_⟩
  dsimp only
  rw [sq]
  refine ⟨?_,sv,F.dx,F.dm,(F.column _ hv).2,rfl,a,b,cube,gx,xg,?_,gm,mg,C.rotate v hv sv,
    xm.trans mx,mx,?_,?_,C.mm,mv,vm,vv⟩
  · ext i
    have h := F.strata i
    rw [C.eq,e] at h
    simp only [mem_univ,mem_insert,mem_singleton,true_iff] at h ⊢
    tauto
  · calc
      _ = (q F.m * q v) * (q F.m * q v) := by rw [mv]
      _ = (q F.m * q F.m) * (q v * q v) := by
        rw [mul_assoc,← mul_assoc (q v),vm,← mv,mul_assoc (q F.m) (q v),mul_assoc]
      _ = _ := by rw [C.mm,vv,mul_add,mul_one,add_mul,add_mul,one_mul,gx,C.hx]; noncomm_ring
  · calc
      _ = (q F.m * q v) * q v := by rw [mv]
      _ = _ := by rw [mul_assoc,vv,mul_add,mul_one,mx]
  · calc
      _ = q v * (q v * q F.m) := by rw [vm]
      _ = _ := by rw [← mul_assoc,vv,add_mul,one_mul,xm,mx]

end CatLib.WZW.ExceptionalThree.Rules
