/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:36:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Presentation
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # Three quantum oscillators with a truncated middle string

In the middle oscillator both directions stop at each multiple of the
order. In each outer oscillator only one direction stops. The positive
simple roots therefore act nilpotently while their product can translate
the two outer indices indefinitely.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Oscillator
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] (q : kˣ)
local notation "Q" => quantumInteger k q
local notation "W" => weight q

def datum (ok : (q:k) ≠ (q:k)⁻¹) : Datum k (Fin 2) where
  A := CartanMatrix.A 2
  diag i := by simp [CartanMatrix.A]
  offDiag_nonpos := CartanMatrix.A_apply_le_zero_of_ne _
  d _ := 1
  pos _ := by decide
  symm i j := by simp [CartanMatrix.A,eq_comm,or_comm]
  q := q
  admissible _ := by simpa using ok

def down (s : ℤ) : k := if Q s = 0 then 0 else 1

theorem stop (s : ℤ) : Q s * down q s = Q s := by
  unfold down
  split <;> simp_all

theorem recurrence (s : ℤ) :
    Q (s+1) + Q (s-1) = (W 1 + W (-1)) * Q s := by
  rw [sub_eq_add_neg,quantumInteger_add,quantumInteger_add,quantumInteger_neg]
  simp only [neg_neg]
  ring

theorem diff (ok : (q:k) ≠ (q:k)⁻¹) (r s : ℤ) :
    Q r * Q (s+1) - Q s * Q (r+1) = Q (r-s) := by
  have h : Q 1 = 1 := by simp [quantumInteger,div_self (sub_ne_zero.mpr ok)]
  rw [quantumInteger_add,quantumInteger_add,h,sub_eq_add_neg r s,quantumInteger_add,
    neg_neg,quantumInteger_neg]
  ring

abbrev Space (k : Type*) [Field k] := (ℤ × ℤ × ℤ) →₀ k
def basis : Basis (ℤ × ℤ × ℤ) k (Space k) := Finsupp.basisSingleOne
local notation "b" => basis (k := k)

def genOp (g : Generator (Fin 2)) : End k (Space k) :=
  (b).constr k fun ⟨r,s,t⟩ => match g with
  | .E i => if i = 0 then down q s • b (r+1,s-1,t) else Q (s+1) • b (r,s+1,t-1)
  | .F i => if i = 0 then (Q r * Q (s+1)) • b (r-1,s+1,t)
    else (Q (t+1) * down q s) • b (r,s-1,t+1)
  | .K i => W (if i = 0 then r-s else s-t) • b (r,s,t)
  | .Kinv i => W (-(if i = 0 then r-s else s-t)) • b (r,s,t)

theorem apply (g : Generator (Fin 2)) (r s t : ℤ) :
    genOp q g (b (r,s,t)) = match g with
    | .E i => if i = 0 then down q s • b (r+1,s-1,t) else Q (s+1) • b (r,s+1,t-1)
    | .F i => if i = 0 then (Q r * Q (s+1)) • b (r-1,s+1,t)
      else (Q (t+1) * down q s) • b (r,s-1,t+1)
    | .K i => W (if i = 0 then r-s else s-t) • b (r,s,t)
    | .Kinv i => W (-(if i = 0 then r-s else s-t)) • b (r,s,t) :=
  (b).constr_basis k _ _

theorem expansion {R : Type*} [Ring R] [Algebra k R] (x y : R) :
    serre q 1 x y = x*x*y - (W 1 + W (-1)) • (x*y*x) + y*x*x := by
  rw [serre,adString_succ,adString_succ,adString_zero,Nat.cast_one,Nat.cast_zero,mul_zero,
    add_zero,show (-1+2*1 : ℤ) = 1 by decide]
  simp only [bracket,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,smul_sub,smul_smul,
    ← weight_add,add_neg_cancel,weight_zero,one_smul,mul_assoc,add_smul]
  abel

theorem both (i j : Fin 2) (ne : i ≠ j) :
    serre q 1 (genOp q (.E i)) (genOp q (.E j)) = 0 ∧
    serre q 1 (genOp q (.F i)) (genOp q (.F j)) = 0 := by
  constructor <;> rw [expansion] <;> apply (b).ext <;> rintro ⟨r,s,t⟩
  all_goals fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp [End.mul_apply,apply,smul_smul]
    rw [← sub_smul,← add_smul]
    apply (show ∀ c : k, c = 0 → ∀ v : Space k, c • v = 0 from by simp)
    have e := recurrence q (s+1)
    rw [add_sub_cancel_right] at e
    have a := stop q s
    have c := stop q (s-1)
    have d := stop q (s+1)
    have f := stop q (s+1+1)
    have g := recurrence q s
    grind only

variable (ok : (q:k) ≠ (q:k)⁻¹)
local notation "D" => datum q ok

theorem relations : Relations D (genOp q) where
  inv_right i := by
    apply (b).ext
    rintro ⟨r,s,t⟩
    simp [End.mul_apply,apply,smul_smul,← weight_add]
  inv_left i := by
    apply (b).ext
    rintro ⟨r,s,t⟩
    simp [End.mul_apply,apply,smul_smul,← weight_add]
  torus i j := by
    apply (b).ext
    rintro ⟨r,s,t⟩
    simp [End.mul_apply,apply,smul_smul,mul_comm]
  pos i j := by
    apply (b).ext
    rintro ⟨r,s,t⟩
    fin_cases i <;> fin_cases j <;>
      simp [End.mul_apply,apply,smul_smul,Datum.w,Datum.param,datum,CartanMatrix.A] <;>
      rw [← mul_assoc,← weight_add,mul_comm] <;> congr 3 <;> omega
  neg i j := by
    apply (b).ext
    rintro ⟨r,s,t⟩
    rw [Datum.w_inv,weight_inv]
    fin_cases i <;> fin_cases j <;>
      simp [End.mul_apply,apply,smul_smul,Datum.param,datum,CartanMatrix.A] <;>
      rw [← mul_assoc,← weight_add,mul_comm] <;> congr 3 <;> omega
  comm i := by
    apply (b).ext
    rintro ⟨r,s,t⟩
    fin_cases i <;> simp [End.mul_apply,apply,smul_smul,Datum.coeff,Datum.param,datum]
    all_goals
      rw [← sub_smul,← sub_smul,smul_smul]
      congr 1
      have a := stop q s
      have c := stop q (s+1)
      have e := diff q ok r s
      have f := diff q ok s t
      have d (i j : ℤ) : Q (i-j) = ((q:k)-(q:k)⁻¹)⁻¹ * (W (i-j) - W (j-i)) := by
        rw [quantumInteger,neg_sub,weight_eq,weight_eq,div_eq_inv_mul]
      rw [← d]
      grind only
  cross i j ne := by
    apply (b).ext
    rintro ⟨r,s,t⟩
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [End.mul_apply,apply,smul_smul]
    all_goals (congr 1; ring)
  serreE i j ne := by
    simpa [Datum.mult,Datum.param,datum,CartanMatrix.A,ne,show i.val + 1 = j.val ∨ j.val + 1 = i.val by omega] using (both q i j ne).1
  serreF i j ne := by
    simpa [Datum.mult,Datum.param,datum,CartanMatrix.A,ne,show i.val + 1 = j.val ∨ j.val + 1 = i.val by omega] using (both q i j ne).2

end CatLib.QuantumGroup.Oscillator
