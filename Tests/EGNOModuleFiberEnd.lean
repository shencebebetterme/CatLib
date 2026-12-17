/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:34:08 +08:00
-/
import CatLib.HopfAlgebra.ModuleFiberEnd

/-! EGNO 1.9.15. The algebra of the forgetful functor, with multiplication in
the order dictated by left modules. -/

open CategoryTheory CatLib CatLib.FiniteEilenbergWatts

universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

noncomputable example : A ≃ₐ[k] End (moduleFiber k A) := moduleFiberEndAlgEquiv k A

example (a b : A) (X : FGModuleCat.{u} A) (x : X) :
    ((moduleFiberEndAlgEquiv k A (a * b)).asHom.app X).hom x = a • (b • x) := by
  rw [moduleFiberEndAlgEquiv_apply, mul_smul]

example (t : End (moduleFiber k A)) :
    (moduleFiberEndAlgEquiv k A).symm t = (t.asHom.app (regular A)).hom (1 : A) := rfl

#print axioms CatLib.moduleFiberEndAlgEquiv
#print axioms CatLib.moduleFiberEndAlgEquiv_apply
#print axioms CatLib.moduleFiberEndAlgEquiv_symm_apply
