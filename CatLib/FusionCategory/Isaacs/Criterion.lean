/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:30:14 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.ClassDimension
public import CatLib.NumberTheory.IntegralPowers

/-! # The rational Isaacs and Frobenius properties

Definitions and monotonicity in §5.1 of Etingof, Nikshych and Ostrik.
The powers use the complex principal branch on the positive real
global and class dimensions. Their exponents are rational throughout.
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


def scale (hs : p.IsSpherical) (s : ℚ) (χ : K →+* ℂ) : ℂ :=
  globalDim p ^ (s : ℂ) * classDim p hs χ ^ (1 - (s : ℂ))

def value (hs : p.IsSpherical) (s : ℚ) (χ : K →+* ℂ) (X : C) : ℂ :=
  scale p hs s χ * χ (of X) / pivotalDimension ℂ p X

def IsIsaacsAt (hs : p.IsSpherical) (s : ℚ) : Prop :=
  ∀ (χ : K →+* ℂ) (X : C) [Simple X], IsIntegral ℤ (value p hs s χ X)

def IsFrobeniusAt (s : ℚ) : Prop :=
  ∀ (X : C) [Simple X], IsIntegral ℤ (globalDim p ^ (s : ℂ) / pivotalDimension ℂ p X)

theorem value_zero (χ : K →+* ℂ) (X : C) :
    value p hs 0 χ X = classDim p hs χ * χ (of X) / pivotalDimension ℂ p X := by
  simp only [value,scale,Rat.cast_zero,Complex.cpow_zero,one_mul,sub_zero,Complex.cpow_one]

theorem value_one (χ : K →+* ℂ) (X : C) :
    value p hs 1 χ X = globalDim p * χ (of X) / pivotalDimension ℂ p X := by
  simp only [value,scale,Rat.cast_one,Complex.cpow_one,sub_self,Complex.cpow_zero,mul_one]

omit [Fintype (SimpleClass C)] in
theorem dim_iso {X Y : C} (e : X ≅ Y) :
    pivotalDimension ℂ p X = pivotalDimension ℂ p Y :=
  congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso p e)

theorem value_iso (s : ℚ) (χ : K →+* ℂ) {X Y : C} (e : X ≅ Y) :
    value p hs s χ X = value p hs s χ Y := by rw [value,value,of_iso e,dim_iso p e]

theorem isaacs_of_simples {s : ℚ}
    (h : ∀ (χ : K →+* ℂ) (i : I), IsIntegral ℤ (value p hs s χ i.rep)) :
    IsIsaacsAt p hs s := by
  intro χ X _
  obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (SimpleClass.of_rep (SimpleClass.of X))
  rw [← value_iso p hs s χ e]
  exact h _ _

theorem scale_mass (s : ℚ) (χ : K →+* ℂ) :
    scale p hs s χ = classDim p hs χ * mass χ ^ (s : ℂ) := by
  rw [scale,mass_eq p hs,positive_div_cpow (globalDim_pos p hs) (classDim_pos p hs χ),
    Complex.cpow_sub _ _ (classDim_pos p hs χ).ne',Complex.cpow_one]
  ring

theorem scale_add (s t : ℚ) (χ : K →+* ℂ) :
    scale p hs (s+t) χ = scale p hs s χ * mass χ ^ (t : ℂ) := by
  rw [scale_mass,scale_mass,Rat.cast_add,Complex.cpow_add _ _ (mass_ne_zero χ),mul_assoc]

variable {p hs}

theorem IsIsaacsAt.mono {s t : ℚ} (h : IsIsaacsAt p hs s) (le : s ≤ t) : IsIsaacsAt p hs t := by
  intro χ X inst
  have e : value p hs t χ X = value p hs s χ X * mass χ ^ ((t-s : ℚ) : ℂ) := by
    rw [value,value,div_mul_eq_mul_div,mul_right_comm,
      ← scale_add,add_sub_cancel]
  rw [e]
  exact (h χ X).mul (integral_rational_power (mass_integral χ) (sub_nonneg.mpr le))

theorem IsFrobeniusAt.mono (hs : p.IsSpherical) {s t : ℚ} (h : IsFrobeniusAt p s) (le : s ≤ t) :
    IsFrobeniusAt p t := by
  intro X inst
  have a := (h X).mul (integral_rational_power (globalDim_integral p) (sub_nonneg.mpr le))
  rw [div_mul_eq_mul_div,← Complex.cpow_add _ _ (globalDim_pos p hs).ne',← Rat.cast_add,
    add_sub_cancel] at a
  exact a

theorem IsFrobeniusAt.isaacs (hs : p.IsSpherical) (h : IsFrobeniusAt p 1) :
    IsIsaacsAt p hs 1 := by
  intro χ X inst
  rw [value_one,← div_mul_eq_mul_div]
  have a := h X
  rw [Rat.cast_one,Complex.cpow_one] at a
  exact a.mul (grothendieck_character_isIntegral χ _)

end CatLib.SphericalCharacter
