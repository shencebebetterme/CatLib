/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:33:27 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.IntegralMoments

/-! # The strong Isaacs property

Etingof, Nikshych and Ostrik, Definition 5.6. The square of the
strong quotient has no fractional powers. In particular, divisibility
by both distinguished class dimensions suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open CategoryTheory MonoidalCategory FusionCenter InducedUnit GrothendieckRing
open scoped Classical ComplexOrder
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "K" => GrothendieckRing C
local notation "I" => SimpleClass C


variable {J : Type*} [Fintype J]

def strongQuotient (hs : p.IsSpherical) (χ ψ : K →+* ℂ) (η : J → K →+* ℂ) : ℂ :=
  joint p hs 0 χ ψ η / (globalDim p * (classDim p hs χ * classDim p hs ψ) ^ (1/2 : ℂ))

def IsStronglyIsaacs (hs : p.IsSpherical) : Prop :=
  ∀ (n : ℕ) (χ ψ : K →+* ℂ) (η : Fin n → K →+* ℂ), IsIntegral ℤ (strongQuotient p hs χ ψ η)

theorem half_sq (x : ℂ) : (x ^ (1/2 : ℂ)) ^ 2 = x := by
  rw [← Complex.cpow_mul_nat]
  norm_num

theorem strong_square (χ ψ : K →+* ℂ) (η : J → K →+* ℂ) :
    strongQuotient p hs χ ψ η ^ 2 =
      (joint p hs 0 χ ψ η / globalDim p) ^ 2 / (classDim p hs χ * classDim p hs ψ) := by
  rw [strongQuotient,div_pow,mul_pow,half_sq,div_pow,div_div]

theorem strong_of_divisible (χ ψ : K →+* ℂ) (η : J → K →+* ℂ)
    (h : IsIntegral ℤ (joint p hs 0 χ ψ η / globalDim p / classDim p hs χ))
    (k : IsIntegral ℤ (joint p hs 0 χ ψ η / globalDim p / classDim p hs ψ)) :
    IsIntegral ℤ (strongQuotient p hs χ ψ η) := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [strong_square,sq,← div_mul_div_comm]
  exact h.mul k

theorem strong_factor (χ ψ : K →+* ℂ) :
    IsIntegral ℤ (globalDim p / (classDim p hs χ * classDim p hs ψ) ^ (1/2 : ℂ)) := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [div_pow,half_sq,sq,← div_mul_div_comm,← mass_eq p hs,← mass_eq p hs]
  exact (mass_integral χ).mul (mass_integral ψ)

variable {p hs}

theorem IsStronglyIsaacs.isaacs [IsMulCommutative (GrothendieckRing C)]
    (h : IsStronglyIsaacs p hs) : IsIsaacsAt p hs 0 := by
  apply isaacs_iff_integral_joint.mpr
  intro n χ ψ η
  have e := (h n χ ψ η).mul (strong_factor p hs χ ψ)
  rw [strongQuotient,div_mul_div_comm,mul_assoc (globalDim p),← sq,half_sq,
    mul_comm (joint p hs 0 χ ψ η),mul_div_mul_left _ _ (globalDim_pos p hs).ne'] at e
  simpa only [Rat.cast_zero,sub_zero,Complex.cpow_one] using e

end CatLib.SphericalCharacter
