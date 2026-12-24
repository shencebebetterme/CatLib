/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:12:16 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurReflection

/-! # The dual star algebra of a dagger Frobenius object

The Fourier transform is the identity on the underlying vector space.
The type synonym keeps composition and convolution distinct.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C]
  {A : C} [MonObj A]

def Dual (_frob : IsBimoduleComultiplication (dagger μ[A])) := (A ⟶ A)

variable (frob : IsBimoduleComultiplication (dagger μ[A]))

instance : AddCommGroup (Dual frob) := inferInstanceAs (AddCommGroup (A ⟶ A))
instance : Module ℂ (Dual frob) := inferInstanceAs (Module ℂ (A ⟶ A))
instance : Mul (Dual frob) := ⟨convolution⟩
instance : One (Dual frob) := ⟨convolutionUnit A⟩
instance : Star (Dual frob) := ⟨reflect frob⟩

def fourier : (A ⟶ A) ≃ₗ[ℂ] Dual frob := LinearEquiv.refl ℂ _

omit [UnitaryMonoidalCategory C] in
theorem fourier_mul (x y : A ⟶ A) :
    fourier frob (convolution x y) = fourier frob x * fourier frob y := rfl

omit [UnitaryMonoidalCategory C] in
theorem fourier_unit : fourier frob (convolutionUnit A) = 1 := rfl

theorem fourier_star (x : A ⟶ A) : star (fourier frob x) = fourier frob (reflect frob x) := rfl

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

instance : Ring (Dual frob) where
  __ := (inferInstance : AddCommGroup (Dual frob))
  left_distrib := convolution_add
  right_distrib := add_convolution
  mul_zero x := map_zero (product A x)
  zero_mul x := map_zero ((product A).flip x)
  mul_assoc := convolution_assoc
  one_mul := unit_convolution
  mul_one := convolution_unit

instance : Algebra ℂ (Dual frob) := Algebra.ofModule smul_convolution convolution_smul

instance : StarRing (Dual frob) where
  star_involutive := reflect_reflect frob
  star_mul := reflect_convolution frob
  star_add := reflect_add frob

instance : StarModule ℂ (Dual frob) := ⟨reflect_smul frob⟩

instance [FiniteDimensional ℂ (A ⟶ A)] : FiniteDimensional ℂ (Dual frob) :=
  Module.Finite.of_surjective (fourier frob).toLinearMap (fourier frob).surjective

end CatLib.QuantumSchur
