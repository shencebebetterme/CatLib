/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:52:57 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Splitting
public import CatLib.FusionCategory.Fibonacci.Pentagon

/-! # The three pentagon cases for Fibonacci fusion

Use the unit and generator outputs with the rightmost pair fusing to
the unit, and the generator output with the last three factors fusing
to the unit. These give the quadratic and fix the unit coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

namespace Split
variable {A : C} (S : Split A)

def obj (A : C) : Bool → C
  | false => 𝟙_ C
  | true => A

def inc : ∀ i j k, obj A k ⟶ obj A i ⊗ obj A j
  | false, false, false => (λ_ (𝟙_ C)).inv
  | false, true, true => (λ_ A).inv
  | true, false, true => (ρ_ A).inv
  | true, true, false => S.cup
  | true, true, true => S.tr
  | _, _, _ => 0

def out : ∀ i j k, obj A i ⊗ obj A j ⟶ obj A k
  | false, false, false => (λ_ (𝟙_ C)).hom
  | false, true, true => (λ_ A).hom
  | true, false, true => (ρ_ A).hom
  | true, true, false => S.cap
  | true, true, true => S.mul
  | _, _, _ => 0

def valid (i j k : Bool) : Bool :=
  if i then j || k else j == k

namespace MatrixData
variable {S} (D : MatrixData S)

def weight (i j k w y p : Bool) : ℂ :=
  if valid i y w && valid j k y && valid p k w && valid i j p then
    if i && j && k then
      if w then (if y then (if p then D.d else D.c) else (if p then D.b else D.a))
      else D.u
    else 1
  else 0

def chart : Chart (obj A) where
  inc := S.inc
  proj := S.out
  off := by
    intro i j k l h
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp_all [inc,out,S.cup_mul,S.tr_cap]
  F := D.weight
  move := by
    intro i j k w y
    cases i <;> cases j <;> cases k <;> cases w <;> cases y <;>
      simp [weight,valid,obj,inc]
    all_goals first
      | exact D.unit
      | exact D.move.trans (add_comm _ _)
      | exact D.stay.trans (add_comm _ _)
      | monoidal

attribute [local instance] simpleOne

variable [Simple A]
local instance objSimple (i : Bool) : Simple (obj A i) := by
  cases i
  · exact simpleOne
  · exact ‹Simple A›

theorem relations :
    D.a ^ 2 + D.b * D.u * D.c = 1 ∧
    D.a * D.b + D.b * D.u * D.d = 0 ∧
    D.a = D.b * D.c * D.u ∧
    D.b * D.d = D.u * D.b * D.d := by
  have p (i j w : Bool) (hi : valid true true i) (hj : valid i true j)
      (hw : valid j true w) (y z : Bool) :=
    D.chart.pentagon (x := true) (i := i) (j := j) (w := w)
      (by cases i <;> simp [chart,inc,out,S.tr_mul,S.cup_cap,obj])
      (by cases i <;> cases j <;> simp_all [chart,inc,out,S.tr_mul,S.cup_cap,valid,obj])
      (by cases j <;> cases w <;> simp_all [chart,inc,out,S.tr_mul,S.cup_cap,valid,obj]) y z
  have h₁ := p false true false rfl rfl rfl false true
  have h₂ := p true true false rfl rfl rfl false true
  have h₃ := p true false true rfl rfl rfl false true
  have h₄ := p true true true rfl rfl rfl true false
  simp [chart,weight,valid] at h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -h₁
  · linear_combination -h₂
  · linear_combination h₃
  · linear_combination h₄

theorem solve : D.u = 1 ∧ D.d = -D.a ∧ D.b * D.c = D.a ∧
    D.a ^ 2 + D.a = 1 ∧ D.c ≠ 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := D.relations
  have ha : D.a ^ 2 + D.a = 1 := by linear_combination h₁ + h₃
  have na : D.a ≠ 0 := by intro h; simp [h] at ha
  have nn := h₃ ▸ na
  have nb := left_ne_zero_of_mul (left_ne_zero_of_mul nn)
  have nc := right_ne_zero_of_mul (left_ne_zero_of_mul nn)
  have hd : D.d ≠ 0 := by
    intro h
    simp [h,na,nb] at h₂
  have hu : D.u = 1 := mul_right_cancel₀ (mul_ne_zero nb hd) (by linear_combination -h₄)
  rw [hu,mul_one] at h₂
  rw [hu,mul_one] at h₃
  refine ⟨hu,?_,h₃.symm,ha,nc⟩
  exact mul_left_cancel₀ nb (by linear_combination h₂)

/-- Scale just the vacuum splitting so that the upper off-diagonal
coefficient is one, without taking a square root. -/
def scale : Split A where
  cup := D.c • S.cup
  cap := D.c⁻¹ • S.cap
  tr := S.tr
  mul := S.mul
  cup_cap := by simp [Linear.smul_comp,Linear.comp_smul,smul_smul,D.solve.2.2.2.2,S.cup_cap]
  tr_mul := S.tr_mul
  cup_mul := by simp [Linear.smul_comp,S.cup_mul]
  tr_cap := by simp [Linear.comp_smul,S.tr_cap]
  total := by simp [Linear.smul_comp,Linear.comp_smul,smul_smul,D.solve.2.2.2.2,S.total]

def scaled : MatrixData D.scale where
  u := 1
  a := D.a
  b := D.a
  c := 1
  d := -D.a
  unit := by
    simp only [scale,Linear.smul_comp,D.unit,D.solve.1,one_smul]
  move := by
    unfold r l ll
    simp only [scale,MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp,Linear.comp_smul]
    change D.c • S.r = D.a • (D.c • S.l) + D.a • S.ll
    rw [D.move,smul_add,smul_smul,smul_smul,smul_smul,mul_comm D.c D.a,mul_comm D.c D.b,
      D.solve.2.2.1]
  stay := by
    unfold rr l ll
    simp only [scale,MonoidalLinear.smul_whiskerRight,Linear.comp_smul,one_smul]
    change S.rr = D.c • S.l + (-D.a) • S.ll
    rw [D.stay,D.solve.2.1]

end MatrixData
end Split
end CatLib.Fibonacci
