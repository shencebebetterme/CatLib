/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:07:47 +08:00
-/
import CatLib.TensorCategory.Module.CanonicalDimensionFusion
import CatLib.TensorCategory.Module.CanonicalDimensionUnimodular

open CategoryTheory MonoidalCategory MonObj
open CatLib CatLib.CanonicalAlgebra CatLib.FrobeniusPairing

-- The invariant is an endomorphism of the unit even in a category without a scalar field.
example {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (A : C) [MonObj A] (φ : RightModules.dualRegular A ≅ RightModules.regular A) :
    dimensionEnd A φ = (leftQuantumTrace (FusionCenter.selfDualLift (regularIso A φ).symm).hom).asHom :=
  dimensionEnd_eq_trace A φ

-- Connectedness suffices for change of form, in arbitrary characteristic.
example (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (A : C) [MonObj A] [HasRightDual A] (hd : Module.finrank k (𝟙_ C ⟶ A) = 1)
    (φ ψ : RightModules.dualRegular A ≅ RightModules.regular A) :
    ∃ t : kˣ, ψ.hom = (t : k) • φ.hom ∧
      (ofRegularIso A ψ).comul = (t : k) • (ofRegularIso A φ).comul ∧
      (ofRegularIso A ψ).counit = ((t⁻¹ : kˣ) : k) • (ofRegularIso A φ).counit := by
  obtain ⟨t, h⟩ := change_of_form k A φ ψ hd
  exact ⟨t, h, change_comul_counit k A φ ψ t h⟩

-- Interpolation leaves the multiplication fixed and allows a decomposable unit.
example (k : Type*) [Field k] [Infinite k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (A : C) [MonObj A] [FiniteDimensional k (A ⟶ A)] (h : IsSeparableAlgebraObject A)
    [c : ComonObj A] (f : IsFrobeniusAlgebraObject A) :
    ∃ d : ComonObj A, @IsFrobeniusAlgebraObject C _ _ A _ d ∧ IsIso (d.comul ≫ μ[A]) :=
  exists_normalized_frobenius k A h c f

#check exterior_dimensionEnd
#check exterior_comul_mul_isIso
#check enveloping_normalized_iff_separable

#print axioms dimensionEnd_eq_trace
#print axioms change_of_form
#print axioms change_comul_counit
#print axioms dimensionEnd_independent
#print axioms internalEnd_dimension_independent
#print axioms fusion_dimensionEnd
#print axioms fusion_normalized_frobenius
#print axioms exterior_dimensionEnd
#print axioms exterior_comul_mul_isIso
#print axioms exists_isIso_pencil
#print axioms exists_frobenius_of_copairing
#print axioms exists_normalized_frobenius
#print axioms separable_of_comul_mul_isIso
#print axioms multifusion_unimodular
#print axioms enveloping_normalized_iff_separable
