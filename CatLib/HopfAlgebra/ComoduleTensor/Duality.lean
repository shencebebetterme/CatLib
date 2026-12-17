/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:00:02 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.DualPairing
public import CatLib.TensorCategory.CoendReconstruction.AntipodePairing
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Left duals of finite-dimensional right comodules (EGNO 5.3.8 and 5.4.1)

Mathlib names the dual on which evaluation is defined on `Xᘁ ⊗ X` a right dual.
No inverse antipode is needed for this side of the pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule

open CategoryTheory MonoidalCategory RightCoaction
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] (X : FiniteRightComodule k H)

/-- The ordinary evaluation, lifted to a morphism of comodules. -/
def dualEvaluation : dual X ⊗ X ⟶ 𝟙_ (FiniteRightComodule k H) :=
  homMk _ <| unitEquiv_colinear.symm.comp <|
    X.coaction.isColinear_evaluation.comp <|
    ((dualEquiv_colinear X).tensor (IsColinear.id X.coaction)).comp
      (tensorEquiv_colinear (dual X) X)

/-- The ordinary coevaluation, lifted to a morphism of comodules. -/
def dualCoevaluation : 𝟙_ (FiniteRightComodule k H) ⟶ X ⊗ dual X :=
  homMk _ <| (tensorEquiv_colinear X (dual X)).symm.comp <|
    ((IsColinear.id X.coaction).tensor (dualEquiv_colinear X).symm).comp <|
    X.coaction.isColinear_coevaluation.comp unitEquiv_colinear

@[simp] theorem dualEvaluation_apply (φ : (dual X).obj) (x : X.obj) :
    unitEquiv k H (linear (dualEvaluation X) ((tensorEquiv (dual X) X).symm (φ ⊗ₜ[k] x))) =
      dualEquiv X φ x := rfl

theorem dualCoevaluation_apply (r : k) :
    tensorEquiv X (dual X) (linear (dualCoevaluation X) ((unitEquiv k H).symm r)) =
      TensorProduct.map LinearMap.id (dualEquiv X).symm.toLinearMap
        (_root_.coevaluation k X.obj r) := rfl

/-- The triangle identities follow from those of the linear dual by faithful forgetting. -/
instance exactPairing : ExactPairing X (dual X) := by
  letI := MatrixCoefficient.vectorPairing ((forget k H).obj X)
  letI : ExactPairing ((forget k H).obj X) ((forget k H).obj (dual X)) :=
    exactPairingCongrRight (Y' := ModuleCat.of k (Module.Dual k ((forget k H).obj X)))
      (dualEquiv X).toModuleIso
  exact ExactPairing.ofFaithful (forget k H) (dualEvaluation X) (dualCoevaluation X) rfl rfl

/-- An antipode suffices for the left duals of EGNO, even for an infinite-dimensional algebra. -/
instance rightRigidCategory : RightRigidCategory (FiniteRightComodule k H) where
  rightDual Y := ⟨dual Y⟩

end CatLib.FiniteRightComodule
