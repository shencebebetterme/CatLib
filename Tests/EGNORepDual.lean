/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:35:05 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.Dual

/-! EGNO 5.3.7(i). Mathlib's right dual is the book's left dual.
The Hopf algebra and the representation spaces can lie in different universes.
-/

namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v
variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    (X : FiniteModuleRep k A)

noncomputable example : RightRigidCategory (FiniteModuleRep k A) := inferInstance
noncomputable example : ExactPairing X (dual X) := inferInstance

example : Xᘁ = dual X := rfl

example (a : A) (φ : Module.Dual k X.V) (x : X.V) :
    (show Module.Dual k X.V from Xᘁ.ρ a φ) x =
      φ (X.ρ (HopfAlgebra.antipode k a) x) :=
  dual_ρ_apply X a φ x

example (φ : Module.Dual k X.V) (x : X.V) :
    (ε_ X Xᘁ).hom.hom (φ ⊗ₜ[k] x) = φ x :=
  dualEvaluation_apply X φ x

example (r : k) : (η_ X Xᘁ).hom.hom r = coevaluation k X.V r :=
  dualCoevaluation_apply X r

#print axioms CatLib.FiniteModuleRep.dualOf
#print axioms CatLib.FiniteModuleRep.dual
#print axioms CatLib.FiniteModuleRep.dual_ρ_apply
#print axioms CatLib.FiniteModuleRep.dualEvaluation_comm
#print axioms CatLib.FiniteModuleRep.dualCoevaluation_comm
#print axioms CatLib.FiniteModuleRep.dualEvaluation
#print axioms CatLib.FiniteModuleRep.dualCoevaluation
#print axioms CatLib.FiniteModuleRep.dualEvaluation_apply
#print axioms CatLib.FiniteModuleRep.dualCoevaluation_apply
#print axioms CatLib.FiniteModuleRep.exactPairing
#print axioms CatLib.FiniteModuleRep.rightRigidCategory

end CatLib.FiniteModuleRep
