/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:42:20 +08:00
-/
import CatLib.CategoryTheory.Abelian.FiniteBimoduleHom

open CategoryTheory Limits CatLib CatLib.FiniteEilenbergWatts
open scoped ModuleCat

universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (M N : FiniteBimodule k A)

example (i : M.V ≅ N.V)
    (h : ∀ a : Aᵐᵒᵖ, (M.action a).asHom ≫ i.hom = i.hom ≫ (N.action a).asHom) :
    Nonempty (M ≅ N) :=
  ⟨FiniteBimodule.isoMk i h⟩

variable [FiniteDimensional k A]

example : M.homFunctor.Additive := inferInstance
example : M.homFunctor.Linear k := inferInstance
example : PreservesFiniteLimits M.homFunctor := inferInstance
example : M.homFunctor.IsRightAdjoint := inferInstance

example {X Y : FGModuleCat.{u} A} (f : regular A ⟶ M.homFunctor.obj X) (g : X ⟶ Y)
    (a : Aᵐᵒᵖ) :
    M.regularHomEquiv Y ((regularEnd A a).asHom ≫ f ≫ M.homFunctor.map g) =
      (M.action a).asHom ≫ M.regularHomEquiv X f ≫ g := by
  rw [M.regularHomEquiv_balance, M.regularHomEquiv_naturality]

#print axioms FiniteBimodule.isoMk
#print axioms FiniteBimodule.homFunctor
#print axioms FiniteBimodule.homFunctor_preservesFiniteLimits
#print axioms FiniteBimodule.homFunctor_isRightAdjoint
#print axioms FiniteBimodule.regularHomEquiv
#print axioms FiniteBimodule.regularHomEquiv_naturality
#print axioms FiniteBimodule.regularHomEquiv_balance
