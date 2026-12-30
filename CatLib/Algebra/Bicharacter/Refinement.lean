/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:28:40 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.Values
public import CatLib.GroupTheory.SymmetricMultiplier
public import CatLib.GroupTheory.RootableUnits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Choose.Basic

/-! # Quadratic refinements of symmetric bicharacters -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ)

open IsSymmetricBicharacter

def Refines (q : A → ℂˣ) : Prop := ∀ a b, q (a+b) = χ a b * (q a * q b)

variable [IsSymmetricBicharacter χ]

theorem nsmul_left (n : ℕ) (a b : A) : χ (n • a) b = χ a b ^ n := by
  induction n with
  | zero => rw [zero_smul,map_zero_left (χ := χ),pow_zero]
  | succ n ih => rw [succ_nsmul,map_add_left (χ := χ),ih,pow_succ]

theorem nsmul_right (n : ℕ) (a b : A) : χ a (n • b) = χ a b ^ n := by
  rw [IsSymmetricBicharacter.symm (χ := χ) a, nsmul_left χ,
    IsSymmetricBicharacter.symm (χ := χ) b]

theorem exists_refinement : ∃ q, Refines χ q := by
  let := rootableByUnitsOfIsAlgClosed ℂ
  let j (x y : Multiplicative A) := χ x.toAdd y.toAdd
  have z (x y t) : j x y * j (x*y) t = j y t * j x (y*t) := by
    simp only [j,toAdd_mul,map_add_left (χ := χ),map_add_right (χ := χ)]
    ac_rfl
  obtain ⟨f,e⟩ := AbelianThreeCocycle.exists_gauge_of_symmetric j z
    (fun _ _ => IsSymmetricBicharacter.symm (χ := χ) _ _)
  exact ⟨fun a => f (Multiplicative.ofAdd a), fun a b =>
    (div_eq_iff_eq_mul.mp (e (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).symm)⟩

variable {χ} {q : A → ℂˣ}

theorem Refines.zero (e : Refines χ q) : q 0 = 1 := by
  have t := e 0 0
  rw [zero_add,map_zero_left (χ := χ),one_mul] at t
  exact mul_left_cancel ((mul_one _).trans t).symm

theorem Refines.nsmul (e : Refines χ q) (n : ℕ) (a : A) :
    q (n • a) = χ a a ^ n.choose 2 * q a ^ n := by
  induction n with
  | zero => simp [e.zero]
  | succ n ih =>
    rw [succ_nsmul,e _ _,ih,nsmul_left χ, Nat.choose_succ_succ, Nat.choose_one_right,pow_add,pow_succ]
    ac_rfl

theorem Refines.pow_odd (e : Refines χ q) {n : ℕ} (hn : Odd n) {a : A} (u : n • a = 0) :
    q a ^ n = 1 := by
  have v : χ a a ^ n = 1 := by rw [← nsmul_left,u,map_zero_left (χ := χ)]
  have d : n ∣ n.choose 2 := by
    obtain ⟨j,rfl⟩ := hn
    refine ⟨j,?_⟩
    rw [Nat.choose_two_right]
    rw [Nat.add_sub_cancel,← mul_assoc,mul_comm (2*j+1) 2,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  have t := e.nsmul n a
  rwa [u,e.zero,orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one v).trans d),one_mul,eq_comm] at t

variable [Fintype A]

theorem pow_card (a b : A) : χ a b ^ Fintype.card A = 1 := by
  apply Units.ext
  simpa using IsSymmetricBicharacter.pow_card χ a b

omit [Fintype A] in
theorem Refines.pow_twice (e : Refines χ q) {n : ℕ} {a : A} (u : n • a = 0) :
    q a ^ (2*n) = 1 := by
  have v : χ a a ^ n = 1 := by rw [← nsmul_left,u,map_zero_left (χ := χ)]
  have t := e.nsmul n a
  rw [u,e.zero] at t
  rw [mul_comm,pow_mul,← inv_eq_of_mul_eq_one_right t.symm,inv_pow,← pow_mul,
    show n.choose 2 * 2 = n * (n-1) by
      clear u v t
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.choose_succ_succ,Nat.choose_one_right,add_mul,ih,Nat.succ_sub_one]
        cases n <;> simp
        ring,pow_mul,v,one_pow,inv_one]

theorem Refines.norm (e : Refines χ q) (a : A) : ‖(q a : ℂ)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := 2*Fintype.card A) _ (by positivity)
  rw [← Units.val_pow_eq_pow_val,e.pow_twice (show Fintype.card A • a = 0 from card_nsmul_eq_zero),Units.val_one]

end CatLib.Bicharacter
