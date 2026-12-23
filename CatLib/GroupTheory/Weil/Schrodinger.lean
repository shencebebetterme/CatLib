/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:36:42 +08:00
-/
module

public import CatLib.GroupTheory.BinaryHyperbolic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-! # The Schrödinger operators of a binary symplectic space -/

@[expose] public section
noncomputable section
namespace CatLib.BinarySymplectic.Weil
open Multiplicative Module Isocategorical SemidirectProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (Y : Type) [AddCommGroup Y] [Module (ZMod 2) Y]
local notation "V" => Space Y
local notation "H" => Y → ℂ
local notation "E" => Module.End ℂ (H)

def J (x y : V) : ℂˣ := sign (y.toAdd.2 x.toAdd.1)

theorem J_mul (x y z : V) : J Y (x*y) z = J Y x z * J Y y z := by
  simp [J, sign_add]

theorem mul_J (x y z : V) : J Y x (y*z) = J Y x y * J Y x z := by
  simp [J, sign_add]

def rho (v : V) : E where
  toFun f x := (sign (v.toAdd.2 x) : ℂ) * f (x + v.toAdd.1)
  map_add' f g := by ext; simp [mul_add]
  map_smul' a f := by ext; simp [mul_left_comm]

theorem rho_apply (v : V) (f : H) (x : Y) :
    rho Y v f x = (sign (v.toAdd.2 x) : ℂ) * f (x + v.toAdd.1) := rfl

@[simp] theorem rho_one : rho Y 1 = 1 := by
  ext f x
  simp [rho_apply, sign]

theorem rho_mul (v w : V) : rho Y v * rho Y w = (J Y v w : ℂ) • rho Y (v*w) := by
  ext f x
  simp only [Module.End.mul_apply, rho_apply, map_add, sign_add, Units.val_mul,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, J, toAdd_mul, Prod.snd_add,
    LinearMap.add_apply, Prod.fst_add, add_assoc]
  ring

variable [FiniteDimensional (ZMod 2) Y]
local notation "p" => hyperbolic Y
local notation "Sp" => BinarySymplectic.symplectic (hyperbolic Y)
local notation "D" => BinarySymplectic.datum (hyperbolic Y)
local notation "X" => BinarySymplectic.character (hyperbolic Y)
local notation "Q" => BinarySymplectic.linearPart (hyperbolic Y)

local instance finiteY : Finite Y := Finite.of_equiv _ (Module.finBasis (ZMod 2) Y).equivFun.toEquiv.symm

theorem commutator (x y : V) : (p).form x y = J Y x y / J Y y x := by
  change sign (_ - _) = _
  rw [sub_eq_add_neg, sign_add]
  have e (a : ZMod 2) : -a = a := by fin_cases a <;> decide
  have f (a : ZMod 2) : (sign a)⁻¹ = sign a := by fin_cases a <;> simp [sign]
  rw [e, div_eq_mul_inv, J, J, f, mul_comm]

theorem rho_ne (v : V) : rho Y v ≠ 0 := by
  intro e
  have h := rho_mul Y v v
  rw [e,zero_mul,(p).square,rho_one] at h
  exact smul_ne_zero (Units.ne_zero _) one_ne_zero h.symm

theorem trace_zero (v : V) (h : v ≠ 1) : LinearMap.trace ℂ (H) (rho Y v) = 0 := by
  obtain ⟨x,hx⟩ := (p).partner h
  have ne : (J Y x (x*v) : ℂ) ≠ J Y (x*v) x := by
    intro e
    apply hx
    have u : (p).form x (x*v) = 1 := by rw [commutator, Units.ext e, div_self']
    rw [map_mul,(p).diag, one_mul, (p).sym] at u
    exact u
  have t := LinearMap.trace_mul_comm (R := ℂ) (rho Y x) (rho Y (x*v))
  rw [rho_mul,rho_mul,mul_comm (x*v) x,← mul_assoc,(p).square,one_mul,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul] at t
  exact Classical.byContradiction fun nz => ne (mul_right_cancel₀ nz t)


theorem dim : finrank ℂ (H) = 2 ^ finrank (ZMod 2) Y := by
  let := Fintype.ofFinite Y
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank
    (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]

theorem independent : LinearIndependent ℂ (rho Y) := by
  let := Fintype.ofFinite (Space Y)
  rw [Fintype.linearIndependent_iff]
  intro f h v
  have e := congrArg (fun T : E => LinearMap.trace ℂ (H) (rho Y v * T)) h
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, mul_zero, map_zero] at e
  rw [Finset.sum_eq_single v] at e
  · rw [rho_mul,(p).square,rho_one,map_smul,LinearMap.trace_one,dim,
      smul_eq_mul,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (by simp)
  · intro w _ ne
    have a : v*w ≠ 1 := fun hw => ne (mul_left_cancel (hw.trans ((p).square v).symm))
    rw [rho_mul,map_smul,trace_zero Y _ a,smul_zero,smul_zero]
  · simp

def basis : Basis (V) ℂ (E) := by
  let := Fintype.ofFinite (Space Y)
  apply basisOfLinearIndependentOfCardEqFinrank (independent Y)
  rw [← Nat.card_eq_fintype_card, space_order, Module.finrank_linearMap, dim, two_mul, pow_add]

@[simp] theorem basis_apply (v : V) : basis Y v = rho Y v := by
  unfold basis
  simp

end CatLib.BinarySymplectic.Weil
