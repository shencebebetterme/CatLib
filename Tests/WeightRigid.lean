/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:51:43 +08:00
-/
import CatLib.HopfAlgebra.Quantum.WeightRigid

/-! # Graded duals and the tensor category of weight modules -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CategoryTheory MonoidalCategory
noncomputable section
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι} (X : WeightModule D)

example : RigidCategory (WeightModule D) := inferInstance
example : TensorCategory k (WeightModule D) := WeightModule.tensorCategory D

example (a : X.Index) : (Xᘁ).p.degree a = -X.p.degree a := rfl
example (a : X.Index) : (ᘁX).p.degree a = -X.p.degree a := rfl

example : (ε_ X Xᘁ).val = FiniteModuleRep.dualEvaluation X.obj := rfl
example : (η_ X Xᘁ).val = FiniteModuleRep.dualCoevaluation X.obj := rfl
example :
    letI := FiniteModuleRep.rigidCategory (Lusztig.hasBijectiveAntipode D)
    (ε_ (ᘁX) X).val = ε_ (ᘁ(X.obj)) X.obj := rfl
example :
    letI := FiniteModuleRep.rigidCategory (Lusztig.hasBijectiveAntipode D)
    (η_ (ᘁX) X).val = η_ (ᘁ(X.obj)) X.obj := rfl

#print axioms WeightModule.rigidCategory
#print axioms WeightModule.isFiberFunctor
#print axioms WeightModule.tensorCategory
