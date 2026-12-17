/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:34:03 +08:00
-/
import CatLib.HopfAlgebra.FiniteTakeuchi

open CategoryTheory CatLib FiniteAbelianCategory
open scoped ModuleCat

universe u v

variable (k : Type u) [Field k] (C : Type v) [Category.{u} C] [Abelian C] [Linear k C]

example : FiniteAbelianCategory k C ↔ HasFiniteAlgebraPresentation k C :=
  finiteAbelianCategory_iff_hasFiniteAlgebraPresentation k C

variable [FiniteAbelianCategory k C]

example : FiniteDimensional k (basicAlgebra k C) := by infer_instance
example : (basicEquivalence k C).functor.Linear k := by infer_instance

example [IsAlgClosed k] :
    IsMulCommutative (basicAlgebra k C ⧸ Ring.jacobson (basicAlgebra k C)) :=
  basicAlgebra_commutative_mod_jacobson k C (split_of_isAlgClosed (k := k) (C := C))

#print axioms finiteRational.eq_isFG
#print axioms FiniteRightComodule.dualEquivalence
#print axioms MatrixCoefficient.coend_finiteDimensional
#print axioms MatrixCoefficient.dualModuleEquivalence
#print axioms finiteAbelianCategory_iff_hasFiniteAlgebraPresentation
#print axioms basicAlgebra_finite
#print axioms basicCoend_pointed
#print axioms basicAlgebra_commutative_mod_jacobson
#print axioms basicEquivalence
#print axioms basicEquivalence_linear
