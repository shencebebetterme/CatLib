/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:16:23 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Hexagon
public import CatLib.FusionCategory.FusionChannels.BraidedRecognition

/-! # Normal form for both Galois roots of the Fibonacci associator -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits BraidedCategory
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open ChannelComparison

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] {A : C}
namespace Split

def basis (S : Split A) : ChannelComparison.Basis valid (obj A) where
  inc := S.inc
  proj := S.out
  off := by
    intro i j a b ne
    cases i <;> cases j <;> cases a <;> cases b <;> simp_all [inc,out,S.cup_mul,S.tr_cap]
  on := by
    intro i j a h
    cases i <;> cases j <;> cases a <;> simp_all [valid,inc,out,obj,S.cup_cap,S.tr_mul]
  zero := by
    intro i j a h
    cases i <;> cases j <;> cases a <;> simp_all [valid,inc]
  total := by
    intro i j
    cases i <;> cases j <;> simp [obj,inc,out]
    rw [add_comm,S.total]

def entries (a : ℂ) (i j l w y p : Bool) : ℂ :=
  if valid i y w && valid j l y && valid p l w && valid i j p then
    if i && j && l then
      if w then (if y then (if p then -a else 1) else a)
      else 1
    else 1
  else 0

def crossings (z : ℂ) (i j a : Bool) : ℂ :=
  if i && j then (if a then z else z ^ 2) else 1

namespace MatrixData
variable {S : Split A} (D : MatrixData S) [Simple A]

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

theorem recouples : D.scale.basis.Recouples (entries D.a) := by
  intro i j l w y
  have e : D.scaled.weight = entries D.a := by
    funext i j l w y p
    simp [weight,entries,scaled]
  rw [← e]
  exact D.scaled.chart.move i j l w y

theorem crosses [BraidedCategory C] {z : ℂ}
    (r : S.tr ≫ (β_ A A).hom = z • S.tr) (s : S.cup ≫ (β_ A A).hom = z ^ 2 • S.cup) :
    D.scale.basis.Crosses (crossings z) := by
  intro i j a
  cases i <;> cases j <;> cases a <;> simp [basis,inc,obj,scale,crossings,r,s,
    braiding_tensorUnit_left,braiding_tensorUnit_right,Linear.smul_comp,smul_comm D.c]
  monoidal

theorem primitive {z : ℂ} (q : z ^ 2 + D.a * z + 1 = 0) :
    IsPrimitiveRoot (-z) 5 := by
  have cycl : z^4 - z^3 + z^2 - z + 1 = 0 := by
    linear_combination (z^2 - (1 + D.a)*z + 1)*q + z^2*D.solve.2.2.2.1
  have pow : (-z)^5 = 1 := by linear_combination -(z+1)*cycl
  have ord : orderOf (-z) = 5 := by
    refine ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left ?_
    intro e
    have h : z = -1 := neg_eq_iff_eq_neg.mp (orderOf_eq_one_iff.mp e)
    rw [h] at cycl
    norm_num at cycl
  exact ord ▸ IsPrimitiveRoot.orderOf (-z)

end MatrixData

variable [BraidedCategory C]

/-- A single crossing eigenvalue determines every coefficient. -/
def Admits (A : C) (z : ℂ) : Prop :=
  ∃ B : ChannelComparison.Basis valid (obj A),
    B.Recouples (entries (-(z^2+1)/z)) ∧ B.Crosses (crossings z)

theorem normal_form [Simple A] (dim : fusionFPDim ℂ A = φ) (S : Split A) :
    ∃ z : ℂ, IsPrimitiveRoot (-z) 5 ∧ Admits A z := by
  obtain ⟨D⟩ := S.data dim
  obtain ⟨z,q,r,s⟩ := D.eigenvalues dim
  refine ⟨z,D.primitive q,D.scale.basis,?_,D.crosses r s⟩
  have hz : z ≠ 0 := by intro e; simp [e] at q
  have h : -(z^2+1)/z = D.a := (div_eq_iff hz).mpr (by linear_combination -q)
  rw [h]
  exact D.recouples

end Split

end CatLib.Fibonacci
