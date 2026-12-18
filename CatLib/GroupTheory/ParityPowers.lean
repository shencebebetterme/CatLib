/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:01:20 +08:00
-/
module

public import CatLib.GroupTheory.IndicatorConjugation
public import CatLib.GroupTheory.ParityCocycle
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.Complex.Basic

/-! # The parity cocycle and its indicator factors -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.Parity
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] (H : Subgroup G) (two : H.index = 2)
    {ω : G → G → G → ℂˣ}

/-- Inflation of the normalized sign cocycle along the quotient by an
index-two subgroup. -/
def sign (a b c : G) : ℂˣ := if a ∉ H ∧ b ∉ H ∧ c ∉ H then -1 else 1

include two in
def grading : G →* Multiplicative (ZMod 2) where
  toFun x := if x ∈ H then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' a b := by
    rw [Subgroup.mul_mem_iff_of_index_two two]
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp +decide [ha,hb]

include two in
theorem sign_eq (a b c : G) :
    sign H a b c = parityAssociator (-1) (grading H two a) (grading H two b) (grading H two c) := by
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> by_cases hc : c ∈ H <;>
    simp [grading,sign,parityAssociator,ha,hb,hc]

include two in
theorem cocycle (h : IsAssociatorCocycle ω) : IsAssociatorCocycle (ω * sign H) := by
  intro a b c d
  have eq := parityAssociator_isCocycle (-1 : ℂˣ) (by simp) (grading H two a)
    (grading H two b) (grading H two c) (grading H two d)
  rw [← map_mul, ← map_mul, ← map_mul] at eq
  simp only [← sign_eq H two] at eq
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm, h a b c d, eq]
  ac_rfl

theorem normalized (n : IsNormalizedAssociator ω) : IsNormalizedAssociator (ω * sign H) := by
  constructor <;> intro a b <;> simp [sign,n.left,n.middle,n.right]

include two in
theorem conjugate_mem (x a : G) : rightConjugation x a ∈ H ↔ a ∈ H := by
  simp only [rightConjugation, MulAut.conj_apply,Subgroup.mul_mem_iff_of_index_two two,
    inv_inv,Subgroup.inv_mem_iff]
  tauto

include two in
theorem multiplier (ω : G → G → G → ℂˣ) (g x y : G) :
    doubleTheta (ω * sign H) g x y = doubleTheta ω g x y * sign H g x y := by
  have e : sign H x y (rightConjugation (x*y) g) = sign H x (rightConjugation x g) y := by
    simp only [sign,conjugate_mem H two,and_comm,and_left_comm]
  simp only [doubleTheta,Pi.mul_apply,e]
  rw [mul_mul_mul_comm,← mul_assoc _ (sign H g x y),mul_div_mul_right_eq_div,mul_div_right_comm]

theorem correction (ω : G → G → G → ℂˣ) {g x s : G} (p : g*s=s*g) (q : x*s=s*x)
    (e : g ∈ H ∨ s ∈ H) :
    conjugationCochain (ω * sign H) s g x = conjugationCochain ω s g x := by
  simp only [conjugationCochain,rightConjugation_target p,rightConjugation_target q]
  rcases e with e | e <;> simp [sign,e]

include two in
theorem pow_mem (x : G) (m : ℕ) : x^m ∈ H ↔ x ∈ H ∨ m % 2 = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Subgroup.mul_mem_iff_of_index_two two,ih]
    by_cases e : x ∈ H
    · simp [e]
    · simp only [e,false_or,iff_false]
      omega

include two in
theorem sign_power (x : G) (m : ℕ) :
    factor (sign H) x (m : ℤ) = if x ∉ H ∧ 2 ≤ m % 4 then -1 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,factor_succ,ih,zpow_natCast,sign,pow_mem H two]
    by_cases hx : x ∈ H
    · simp [hx]
    simp only [hx,not_false_eq_true,true_and,false_or,and_true]
    split_ifs <;> simp <;> omega

include two in
theorem test {g x : G} {m : ℕ} (p : (g*x)^m=x^m) :
    g ∈ H ∨ m % 2 = 0 := by
  have eq := (pow_mem H two (g*x) m).symm.trans
    ((iff_of_eq (congrArg (· ∈ H) p)).trans (pow_mem H two x m))
  rw [Subgroup.mul_mem_iff_of_index_two two] at eq
  tauto

def phase (g : G) (m : ℕ) : ℂˣ := if g ∉ H ∧ m % 4 = 2 then -1 else 1

include two in
theorem ratio_eq {g x : G} {m : ℕ} (p : (g*x)^m=x^m) :
    factor (sign H) x (m : ℤ) / factor (sign H) (g*x) (m : ℤ) = phase H g m := by
  have e := test H two p
  rw [sign_power H two,sign_power H two,phase,Subgroup.mul_mem_iff_of_index_two two]
  by_cases hg : g ∈ H
  · simp [hg]
  have he := e.resolve_left hg
  have eq : 2 ≤ m % 4 ↔ m % 4 = 2 := by omega
  by_cases hx : x ∈ H <;> by_cases hm : m % 4 = 2 <;> simp [hg,hx,eq,hm]

end CatLib.GroupIndicator.Parity
