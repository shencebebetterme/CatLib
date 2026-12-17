/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:17:25 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.Regular

open CatLib CatLib.FiniteModuleRep CatLib.QuantumDouble
open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (X Y B : FiniteModuleRep k H)

#check regular
#check regular_apply
#check eq_of_regular
#check regularHomEquiv
#check regularHomEquiv_symm_apply
#check regularTensorHomEquiv
#check tensorRegularHomEquiv
#check eq_of_regularTensor
#check eq_of_tensorRegular
#check regularNatEquiv
#check regularNat_apply
#check eq_of_regularNat

example (f : X.V →ₗ[k] Y.V) (x : X.V) :
    ((regularTensorHomEquiv k H X Y).symm f).hom.hom ((1 : H) ⊗ₜ[k] x) = f x :=
  regularTensorHomEquiv_symm_apply k H X Y f x

example (f : X.V →ₗ[k] Y.V) (x : X.V) :
    ((tensorRegularHomEquiv k H X Y).symm f).hom.hom (x ⊗ₜ[k] (1 : H)) = f x :=
  tensorRegularHomEquiv_symm_apply k H X Y f x

example (α : tensorLeft (regular k H) ⟶ tensorRight B) :
    regularNatEquiv k H B α =
      (α.app (regular k H)).hom.hom ((1 : H) ⊗ₜ[k] (1 : H)) :=
  regularNatEquiv_apply k H B α

example (h : H) (b : B.V) (x : X.V) :
    (((regularNatEquiv k H B).symm (h ⊗ₜ[k] b)).app X).hom.hom ((1 : H) ⊗ₜ[k] x) =
      X.ρ h x ⊗ₜ[k] b := by
  rw [regularNatEquiv_symm_apply, TensorProduct.map_tmul]
  rfl

#print axioms CatLib.QuantumDouble.regularHomEquiv
#print axioms CatLib.QuantumDouble.regularTensorHomEquiv_apply
#print axioms CatLib.QuantumDouble.tensorRegularHomEquiv_apply
#print axioms CatLib.QuantumDouble.regularNatEquiv
#print axioms CatLib.QuantumDouble.regularNatEquiv_symm_apply
#print axioms CatLib.QuantumDouble.eq_of_regularNat
