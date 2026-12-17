/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:46:10 +08:00
-/
import CatLib.HopfAlgebra.ComoduleTensor.RingCategory

/-! EGNO §§5.2 and 5.4. Arbitrary bialgebras, with no dimension hypothesis. -/

namespace CatLib.FiniteRightComodule
open CategoryTheory MonoidalCategory
open scoped ModuleCat TensorProduct

universe u
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
    (X Y : FiniteRightComodule k H)

example : RingCategory k (FiniteRightComodule k H) := inferInstance
example : IsFiberFunctor k (forget k H) := isFiberFunctor k H

example (x : X.obj) (y : Y.obj) :
    (X ⊗ Y).coaction.coact ((tensorEquiv X Y).symm (x ⊗ₜ[k] y)) =
      (tensorEquiv X Y).symm.toLinearMap.rTensor H
        (RightCoaction.combine (X.coaction.coact x) (Y.coaction.coact y)) :=
  tensor_coact X Y x y

example (r : k) : (𝟙_ (FiniteRightComodule k H)).coaction.coact ((unitEquiv k H).symm r) =
    (unitEquiv k H).symm r ⊗ₜ[k] (1 : H) := unit_coact r

#print axioms CatLib.RightCoaction.tensor
#print axioms CatLib.RightCoaction.tensor_coact_tmul
#print axioms CatLib.RightCoaction.combine_tmul
#print axioms CatLib.RightCoaction.underlyingEquiv_coact
#print axioms CatLib.FiniteRightComodule.tensor_coact
#print axioms CatLib.FiniteRightComodule.unit_coact
#print axioms CatLib.FiniteRightComodule.monoidalCategory
#print axioms CatLib.FiniteRightComodule.forget_monoidal
#print axioms CatLib.FiniteRightComodule.isFiberFunctor
#print axioms CatLib.FiniteRightComodule.ringCategory

end CatLib.FiniteRightComodule
