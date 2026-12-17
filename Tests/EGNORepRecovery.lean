/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:28:56 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Recovery

/-! EGNO 5.2.3. Reconstruct the original bialgebra from its forgetful functor. -/

namespace CatLib.FiniteModuleRep
open CategoryTheory

universe u
variable (k A : Type u) [Field k] [Ring A] [Bialgebra k A] [FiniteDimensional k A]

attribute [local instance] FiberEnd.bialgebra

noncomputable example : A ≃ₐc[k] End (forget k A) := endBialgEquiv k A

example (a : A) (X : FiniteModuleRep k A) (x : X.V) :
    ((endBialgEquiv k A a).asHom.app X).hom x = X.ρ a x :=
  endBialgEquiv_apply k A a X x

example (a : A) :
    Coalgebra.counit (R := k) (endBialgEquiv k A a) = Coalgebra.counit (R := k) a :=
  counit_endAlgEquiv k A a

example (a : A) :
    Coalgebra.comul (R := k) (endBialgEquiv k A a) =
      TensorProduct.map (endAlgEquiv k A).toLinearMap (endAlgEquiv k A).toLinearMap
        (Coalgebra.comul (R := k) a) :=
  comul_endAlgEquiv k A a

#print axioms CatLib.FiniteModuleRep.counit_endAlgEquiv
#print axioms CatLib.FiniteModuleRep.comul_endAlgEquiv
#print axioms CatLib.FiniteModuleRep.endBialgEquiv
#print axioms CatLib.FiniteModuleRep.endBialgEquiv_apply

end CatLib.FiniteModuleRep
