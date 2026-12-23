/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:38:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Oscillator

/-! # Simple-root powers and the unbounded composite shift -/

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
local notation "b" => basis (k := k)
local notation "X" => genOp q

variable {l : ℕ} (hl : 0 < l) (hq : q ^ l = 1)

include hq

theorem multiple {s : ℤ} (h : (l:ℤ) ∣ s) : Q s = 0 := by
  obtain ⟨a,rfl⟩ := h
  simp [quantumInteger,zpow_neg,zpow_mul,← Units.val_pow_eq_pow_val,hq]

theorem descending (m : ℕ) (r s t : ℤ) (h : (l:ℤ) ∣ s-m) :
    (X (.E 0) ^ (m+1)) (b (r,s,t)) = 0 ∧ (X (.F 1) ^ (m+1)) (b (r,s,t)) = 0 := by
  induction m generalizing r s t with
  | zero =>
    have e : Q s = 0 := multiple q hq (by simpa using h)
    simp [apply,down,e]
  | succ m ih =>
    have e : (l:ℤ) ∣ s-1-m := by convert h using 1; push_cast; ring
    constructor <;> rw [pow_succ,End.mul_apply,apply] <;>
      simp [(ih (r+1) _ t e).1,(ih r _ (t+1) e).2]

theorem ascending (m : ℕ) (r s t : ℤ) (h : (l:ℤ) ∣ s+1+m) :
    (X (.E 1) ^ (m+1)) (b (r,s,t)) = 0 ∧ (X (.F 0) ^ (m+1)) (b (r,s,t)) = 0 := by
  induction m generalizing r s t with
  | zero =>
    have e : Q (s+1) = 0 := multiple q hq (by simpa using h)
    simp [apply,e]
  | succ m ih =>
    have e : (l:ℤ) ∣ s+1+1+m := by convert h using 1; push_cast; ring
    constructor <;> rw [pow_succ,End.mul_apply,apply] <;>
      simp [(ih r _ (t-1) e).1,(ih (r-1) _ t e).2]

include hl

theorem nilpotent (i : Fin 2) : X (.E i)^l = 0 ∧ X (.F i)^l = 0 := by
  have e (s : ℤ) : ∃ m : ℕ, m < l ∧ (l:ℤ) ∣ s-m := by
    have p := Int.emod_nonneg s (show (l:ℤ) ≠ 0 by omega)
    have t := Int.emod_lt s (show (l:ℤ) ≠ 0 by omega)
    refine ⟨(s%l).toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg p]
    exact Int.dvd_self_sub_emod
  have grow (Y : End k (Space k)) (x : Space k) (m : ℕ) (lt : m < l)
      (z : (Y^(m+1)) x = 0) : (Y^l) x = 0 := by
    obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le lt
    rw [et,add_comm,pow_add,End.mul_apply,z,map_zero]
  constructor <;> apply (b).ext <;> rintro ⟨r,s,t⟩
  all_goals
    obtain ⟨m,hm,em⟩ := e s
    obtain ⟨a,ha,ea⟩ := e (-(s+1))
    rw [show -(s+1)-(a:ℤ) = -(s+1+a) by ring,dvd_neg] at ea
    obtain ⟨u,v⟩ := descending q hq m r s t em
    obtain ⟨w,z⟩ := ascending q hq a r s t ea
    fin_cases i <;> first | exact grow _ _ m hm u | exact grow _ _ m hm v |
      exact grow _ _ a ha w | exact grow _ _ a ha z

omit hl in
theorem toral (i : Fin 2) : X (.K i)^l = 1 := by
  apply (b).ext
  rintro ⟨r,s,t⟩
  let j := if i = 0 then r-s else s-t
  have step (m : ℕ) : (X (.K i)^m) (b (r,s,t)) = (W j)^m • b (r,s,t) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,End.mul_apply,apply,map_smul,ih,smul_smul,pow_succ']
  have e : (W j)^l = 1 := by
    rw [weight,← Units.val_pow_eq_pow_val,← zpow_natCast,← zpow_mul,
      mul_comm,zpow_mul,zpow_natCast,hq,one_zpow,Units.val_one]
  rw [step,e,one_smul,End.one_apply]

omit hl hq in
theorem shift (ok : (q:k) ≠ (q:k)⁻¹) (m : ℕ) :
    ((X (.E 0) * X (.E 1))^m) (b (0,0,0)) = b (m,0,-(m:ℤ)) := by
  have e : Q 1 = 1 := by simp [quantumInteger,div_self (sub_ne_zero.mpr ok)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',End.mul_apply,ih,End.mul_apply,apply]
    simp [apply,down,e,sub_eq_add_neg,add_comm]

omit hl hq in
theorem independent (ok : (q:k) ≠ (q:k)⁻¹) :
    LinearIndependent k (fun m : ℕ => (X (.E 0) * X (.E 1))^m) := by
  apply LinearIndependent.of_comp (LinearMap.applyₗ (b (0,0,0)))
  change LinearIndependent k (fun m : ℕ => ((X (.E 0) * X (.E 1))^m) (b (0,0,0)))
  simp_rw [shift q ok]
  exact (b).linearIndependent.comp (fun m : ℕ => ((m:ℤ),0,-(m:ℤ)))
    (fun m n h => by simpa using congrArg Prod.fst h)

end CatLib.QuantumGroup.Oscillator
