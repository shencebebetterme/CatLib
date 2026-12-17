/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:34:25 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual

noncomputable section
open CategoryTheory CatLib CatLib.FiniteModuleRep
open scoped TensorProduct
universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    (h : HasBijectiveAntipode k A) (X : FiniteModuleRep k A)

example : RigidCategory (FiniteModuleRep k A) := rigidCategory h
example : ExactPairing (inverseDual h X) X := inverseExactPairing h X
example (a : A) (φ : Module.Dual k X.V) (x : X.V) :
    (show Module.Dual k X.V from (inverseDual h X).ρ a φ) x = φ (X.ρ (h.inverse a) x) :=
  inverseDual_ρ_apply h X a φ x

#print axioms CatLib.HasBijectiveAntipode.inverse_mul
#print axioms CatLib.FiniteModuleRep.inverseDual_ρ_apply
#print axioms CatLib.FiniteModuleRep.bidualIso
#print axioms CatLib.FiniteModuleRep.inverseExactPairing
#print axioms CatLib.FiniteModuleRep.inverseEvaluation_apply
#print axioms CatLib.FiniteModuleRep.inverseCoevaluation_apply
#print axioms CatLib.FiniteModuleRep.rigidCategory
