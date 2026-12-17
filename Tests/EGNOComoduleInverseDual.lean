/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:01:10 +08:00
-/
import CatLib.HopfAlgebra.ComoduleTensor.Rigidity

/-! EGNO 5.3.8 and 5.4.1(3). No finite-dimensionality assumption on the Hopf algebra. -/

noncomputable section
namespace CatLib.FiniteRightComodule

open CategoryTheory MonoidalCategory
open scoped TensorProduct ModuleCat

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (h : HasBijectiveAntipode k H) (X : FiniteRightComodule k H)

example : ExactPairing (inverseDual h X) X := inverseExactPairing h X
example : RigidCategory (FiniteRightComodule k H) := rigidCategory h
example : letI := rigidCategory h; IsTensorCategory k (FiniteRightComodule k H) :=
  isTensorCategory h
example : TensorCategory k (FiniteRightComodule k H) := tensorCategory h

example (x : X.obj) (φ : (inverseDual h X).obj) :
    letI := inverseExactPairing h X
    unitEquiv k H (linear (ε_ (inverseDual h X) X)
      ((tensorEquiv X (inverseDual h X)).symm (x ⊗ₜ[k] φ))) = inverseDualEquiv h X φ x :=
  inverseEvaluation_apply h X x φ

example :
    letI := inverseExactPairing h X
    TensorProduct.map (inverseDualEquiv h X).toLinearMap LinearMap.id
        (tensorEquiv (inverseDual h X) X
          (linear (η_ (inverseDual h X) X) ((unitEquiv k H).symm 1))) =
      TensorProduct.comm k X.obj (Module.Dual k X.obj) (coevaluation k X.obj 1) :=
  inverseCoevaluation_apply h X

#print axioms CatLib.FiniteRightComodule.inverseExactPairing
#print axioms CatLib.FiniteRightComodule.inverseEvaluation_apply
#print axioms CatLib.FiniteRightComodule.inverseCoevaluation_apply
#print axioms CatLib.FiniteRightComodule.rigidCategory
#print axioms CatLib.FiniteRightComodule.isTensorCategory
#print axioms CatLib.FiniteRightComodule.tensorCategory

end CatLib.FiniteRightComodule
