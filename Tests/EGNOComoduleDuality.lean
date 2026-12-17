/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:00:45 +08:00
-/
import CatLib.HopfAlgebra.ComoduleTensor.Duality

open CategoryTheory MonoidalCategory CatLib CatLib.FiniteRightComodule
open scoped ModuleCat TensorProduct

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] (X : FiniteRightComodule k H)

#check RightCoaction.dualOf_eval
#check RightCoaction.isColinear_evaluation
#check RightCoaction.isColinear_coevaluation
#check dualOfEquiv_colinear
#check dualEquiv_colinear
#check dualEvaluation_apply
#check dualCoevaluation_apply

noncomputable example : RightRigidCategory (FiniteRightComodule k H) := inferInstance

example (φ : (dual X).obj) (x : X.obj) :
    unitEquiv k H (linear (ε_ X (dual X)) ((tensorEquiv (dual X) X).symm (φ ⊗ₜ[k] x))) =
      dualEquiv X φ x := dualEvaluation_apply X φ x

example (r : k) :
    tensorEquiv X (dual X) (linear (η_ X (dual X)) ((unitEquiv k H).symm r)) =
      TensorProduct.map LinearMap.id (dualEquiv X).symm.toLinearMap
        (_root_.coevaluation k X.obj r) := dualCoevaluation_apply X r

#print axioms RightCoaction.comul_contractLeft
#print axioms RightCoaction.isColinear_evaluation
#print axioms RightCoaction.isColinear_coevaluation
#print axioms FiniteRightComodule.dual
#print axioms FiniteRightComodule.exactPairing
#print axioms FiniteRightComodule.rightRigidCategory
