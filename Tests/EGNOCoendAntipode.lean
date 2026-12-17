/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:49:47 +08:00
-/
import CatLib.TensorCategory.CoendReconstruction.Antipode

/-! EGNO 5.4.1(2) and (3). No finite-category or finite-coend assumption. -/

noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits
universe u

variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] [HasCoend (bifunctor F)]
    [∀ X, FiniteDimensional k (F.obj X)]

section OneSided
variable [RightRigidCategory C]

example : HopfAlgebra k (Coend F) := inferInstance

example (a : CategoryTheory.End F) (z : Coend F) :
    evaluate F a (HopfAlgebra.antipode k z) = evaluate F (FiberEnd.antipode k F a) z :=
  evaluate_antipode F a z

example (X Y : C) [ExactPairing X Y] (y : F.obj Y) (x : F.obj X) :
    HopfAlgebra.antipode k (coeff F X (fiberForm F X Y y) x) =
      coeff F Y (fiberFormFlip F X Y x) y :=
  antipode_coeff_pair F X Y y x

end OneSided

variable [RigidCategory C]

example : HasBijectiveAntipode k (Coend F) := hasBijectiveAntipode F
example (z : Coend F) : inverseAntipode F (HopfAlgebra.antipode k z) = z :=
  inverseAntipode_leftInverse F z

example (z : Coend F) : HopfAlgebra.antipode k (inverseAntipode F z) = z :=
  inverseAntipode_rightInverse F z

example : Function.Bijective (FiberEnd.antipode k F) := end_antipode_bijective F

#print axioms CatLib.MatrixCoefficient.fiberForm_coevaluation
#print axioms CatLib.MatrixCoefficient.antipode_coeff_pair
#print axioms CatLib.MatrixCoefficient.evaluate_antipode
#print axioms CatLib.MatrixCoefficient.mul_antipode_lTensor_comul
#print axioms CatLib.MatrixCoefficient.mul_antipode_rTensor_comul
#print axioms CatLib.MatrixCoefficient.hopfAlgebra
#print axioms CatLib.MatrixCoefficient.inverseAntipode_leftInverse
#print axioms CatLib.MatrixCoefficient.inverseAntipode_rightInverse
#print axioms CatLib.MatrixCoefficient.antipode_bijective
#print axioms CatLib.MatrixCoefficient.hasBijectiveAntipode
#print axioms CatLib.MatrixCoefficient.antipodeEquiv
#print axioms CatLib.MatrixCoefficient.end_antipode_bijective

end CatLib.MatrixCoefficient
