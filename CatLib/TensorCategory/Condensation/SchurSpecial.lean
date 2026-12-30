/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:02:22 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurModel

/-! # Weight multiplicativity and specialness in a Frobenius model
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open UnitaryMonoidalCategory MonoidalPreadditive MonoidalLinear Limits
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
variable {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C} [MonObj A]
    {I B : Type*} [Fintype I] [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    {E : Coordinates I A} {s : ScalarUnit C} {frob : IsBimoduleComultiplication (dagger μ[A])}
    {P : FusionBialgebra I B} (M : Model E s frob P)

namespace Model
include M

theorem unit : E.eval (P.fourier.symm 1) = convolutionUnit A := by
  apply (fourier frob).injective
  rw [← M.transform,LinearEquiv.apply_symm_apply,map_one,fourier_unit]

theorem mass_eq : mass s A = 1 := by
  rw [← haar_unit,← M.unit,← M.integral,P.normalized]

theorem isometry : η[A] ≫ dagger η[A] = 𝟙 (𝟙_ C) := by
  rw [← scalar_eq s (η[A] ≫ dagger η[A]),← mass,M.mass_eq,one_smul]

theorem nonzero : η[A] ≠ 0 := fun z => id_unit s (by rw [← M.isometry,z,zero_comp])

theorem special : dagger μ[A] ≫ μ[A] = P.integral 1 • 𝟙 A := by
  have h := convolution_id s frob (connected_of_commuting s E.commuting M.nonzero) M.nonzero (𝟙 A)
  rw [M.integral,E.one]
  rwa [M.mass_eq,div_one,convolution,id_tensorHom_id,id_comp] at h

theorem constant_pos : 0 < P.integral 1 := by
  have n : 𝟙 A ≠ 0 := fun z => M.nonzero (by rw [← comp_id η[A],z,comp_zero])
  have h := haar_positive s frob (connected_of_commuting s E.commuting M.nonzero) M.nonzero n
  rw [M.integral,E.one]
  rwa [DaggerCategory.dagger_id,id_comp] at h

theorem multiplicative : P.weights.Multiplicative := by
  apply P.multiplicative_iff_square.mpr
  refine ⟨P.integral 1,M.comparison.injective ?_⟩
  change M.comparison (P.fourier 1 * P.fourier 1) = M.comparison (P.integral 1 • P.fourier 1)
  rw [map_mul,map_smul,M.transform,E.one,← fourier_mul,convolution,id_tensorHom_id,id_comp,
    M.special,map_smul]

end Model

end CatLib.QuantumSchur
