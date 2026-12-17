/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:44:50 +08:00
-/
import CatLib.TensorCategory.CoendReconstruction.Bialgebra

open CategoryTheory Limits MonoidalCategory Module CatLib CatLib.MatrixCoefficient
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

noncomputable section

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] [HasCoend (bifunctor F)]

example : Algebra k (Coend F) := inferInstance

example (X Y : C) (φ : Dual k (F.obj X)) (ψ : Dual k (F.obj Y))
    (x : F.obj X) (y : F.obj Y) :
    coeff F X φ x * coeff F Y ψ y =
      coeff F (X ⊗ Y) (FiniteDual.pair φ ψ ∘ₗ (δ F X Y).hom) ((μ F X Y).hom (x ⊗ₜ[k] y)) := by
  rw [coeff_mul_coeff, tensorForm_eq]

variable [∀ X, FiniteDimensional k (F.obj X)]

example : Bialgebra k (Coend F) := inferInstance

example : (bialgebra F).toCoalgebra = coalgebra F := rfl

example (a b : Coend F) :
    comul F (a * b) = comul F a * comul F b :=
  Bialgebra.comul_mul (R := k) a b

#check coeff_mul_coeff
#check one_eq_coeff
#check bialgebra
#print axioms liftCoeff_coeff
#print axioms coeff_induction
#print axioms tensorForm_apply
#print axioms tensorVector_ext
#print axioms multiplication
#print axioms coeff_mul_coeff
#print axioms one_eq_coeff
#print axioms coeff_mul_assoc
#print axioms ring
#print axioms algebra
#print axioms counit_coeff
#print axioms comul_coeff_of_basis
#print axioms tensorBasis_coord
#print axioms evaluate_one
#print axioms comul_unit
#print axioms comul_coeff_mul_coeff
#print axioms bialgebra
