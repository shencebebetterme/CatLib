/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:40:41 +08:00
-/
module

public import CatLib.GroupTheory.Weil.Phase
public import Mathlib.Algebra.Central.End

/-! # The projective Weil action via the algebra of Schrödinger operators -/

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

variable [FiniteDimensional (ZMod 2) Y]
local notation "p" => hyperbolic Y
local notation "Sp" => BinarySymplectic.symplectic (hyperbolic Y)
local notation "D" => BinarySymplectic.datum (hyperbolic Y)
local notation "X" => BinarySymplectic.character (hyperbolic Y)
local notation "Q" => BinarySymplectic.linearPart (hyperbolic Y)

local notation "S" => system Y
local notation "T" => APs Y
local notation "L" => BinarySymplectic.projection (hyperbolic Y) (system Y)

theorem phase_one (v : V) : phase Y 1 v = 1 := by
  have e := phase_mul Y 1 1 v
  rw [one_mul,map_one] at e
  exact mul_left_cancel (a := phase Y 1 v) (e.symm.trans (mul_one _).symm)

theorem phase_unit (g : T) : phase Y g 1 = 1 := by
  simp [phase]

def action (g : T) : (E) →ₗ[ℂ] (E) :=
  (basis Y).constr ℂ fun v => (phase Y g v : ℂ) • rho Y ((L g).val v)

theorem action_apply (g : T) (v : V) :
    action Y g (rho Y v) = (phase Y g v : ℂ) • rho Y ((L g).val v) := by
  conv_lhs => rw [← basis_apply]
  exact (basis Y).constr_basis ℂ _ v

theorem action_one (f : E) : action Y 1 f = f := by
  have h : action Y 1 = LinearMap.id := by
    apply (basis Y).ext
    intro v
    rw [basis_apply, action_apply, phase_one,map_one,Units.val_one,one_smul]
    rfl
  rw [h]; rfl

theorem action_comp (g h : T) (f : E) : action Y (g*h) f = action Y g (action Y h f) := by
  have e : action Y (g*h) = (action Y g).comp (action Y h) := by
    apply (basis Y).ext
    intro v
    rw [basis_apply,LinearMap.comp_apply,action_apply,action_apply,map_smul,action_apply,
      phase_mul,map_mul,Units.val_mul,smul_smul,mul_comm]
    rfl
  rw [e]; rfl

theorem action_mul (g : T) (f h : E) :
    action Y g (f*h) = action Y g f * action Y g h := by
  let A := action Y g
  suffices A.comp (LinearMap.mulRight ℂ h) =
      (LinearMap.mulRight ℂ (A h)).comp A from DFunLike.congr_fun this f
  apply (basis Y).ext
  intro x
  suffices A.comp (LinearMap.mulLeft ℂ (basis Y x)) =
      (LinearMap.mulLeft ℂ (A (basis Y x))).comp A from DFunLike.congr_fun this h
  apply (basis Y).ext
  intro y
  simp only [A, basis_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, rho_mul,
    map_smul, action_apply, smul_mul_assoc, smul_smul,
    map_mul, ← Units.val_mul]
  rw [mul_comm (J Y x y), phase_product, mul_assoc, mul_left_comm (phase Y g x)]

def conjugation : (T) →* ((E) ≃ₐ[ℂ] (E)) :=
  MonoidHom.mk' (fun g => AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (action Y g) (action Y g⁻¹)
      (LinearMap.ext fun f => by rw [LinearMap.comp_apply, ← action_comp, mul_inv_cancel, action_one]; rfl)
      (LinearMap.ext fun f => by rw [LinearMap.comp_apply, ← action_comp, inv_mul_cancel, action_one]; rfl))
    (by
      change action Y g 1 = 1
      rw [← rho_one Y, action_apply, phase_unit,map_one,Units.val_one,one_smul])
    (action_mul Y g)) (fun g h => AlgEquiv.ext (action_comp Y g h))

/-- A lift of the action to linear maps, unique up to scalar. -/
def lift (g : T) : (H) ≃ₗ[ℂ] (H) :=
  ((conjugation Y g).eq_linearEquivConjAlgEquiv).choose

theorem lift_spec (g : T) : (lift Y g).conjAlgEquiv ℂ = conjugation Y g :=
  (conjugation Y g).eq_linearEquivConjAlgEquiv.choose_spec.symm

theorem lift_rho (g : T) (v : V) :
    (lift Y g).conjAlgEquiv ℂ (rho Y v) = (phase Y g v : ℂ) • rho Y ((L g).val v) := by
  rw [lift_spec]
  exact action_apply Y g v

theorem conjugate_product {G U : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
    (P : G →* (Module.End ℂ U ≃ₐ[ℂ] Module.End ℂ U)) (A : G → U ≃ₗ[ℂ] U)
    (hA : ∀ g, (A g).conjAlgEquiv ℂ = P g) (g h : G) :
    ∃ c : ℂˣ, (A h).trans (A g) = c • A (g*h) := by
  apply (LinearEquiv.conjAlgEquiv_ext_iff' _ _).mp
  rw [hA,map_mul,← hA,← hA]
  rfl

theorem projective (g h : T) :
    ∃ c : ℂˣ, (lift Y h).trans (lift Y g) = c • lift Y (g*h) :=
  conjugate_product (conjugation Y) (lift Y) (lift_spec Y) g h

end CatLib.BinarySymplectic.Weil
