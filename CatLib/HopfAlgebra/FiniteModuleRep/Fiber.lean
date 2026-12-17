/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:22:07 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Equivalence
public import CatLib.HopfAlgebra.ModuleFiberEnd
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence

/-!
# Endomorphisms of the representation fiber functor (EGNO Theorem 5.2.3)

Transport the regular-module calculation along the equivalence with finitely
generated modules. The resulting isomorphism sends an element of the algebra
to its action in every representation, with no reversal of multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory Limits

universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- A finite-dimensional algebra is the algebra of natural endomorphisms of
its forgetful functor on finite-dimensional left representations. -/
def endAlgEquiv : A ≃ₐ[k] End (forget k A) :=
  (moduleFiberEndAlgEquiv k A).trans <|
    (endAlgEquivOfPrecomp k (fgEquivalence k A) (moduleFiber k A)).trans <|
      endAlgEquivOfIso k (toFGForgetIso k A)

/-- Each component of the reconstructed natural transformation acts by the
given representation. -/
@[simp] theorem endAlgEquiv_apply (a : A) (X : FiniteModuleRep k A) (x : X.V) :
    ((endAlgEquiv k A a).asHom.app X).hom x = X.ρ a x := rfl

/-- The inverse recovers the element by evaluating on one in the regular representation. -/
@[simp] theorem endAlgEquiv_symm_apply (t : End (forget k A)) :
    (endAlgEquiv k A).symm t =
      (t.asHom.app ((ofFG k A).obj (FiniteEilenbergWatts.regular A))).hom (1 : A) := by
  obtain ⟨a, rfl⟩ := (endAlgEquiv k A).surjective t
  rw [AlgEquiv.symm_apply_apply]
  exact (mul_one a).symm

end CatLib.FiniteModuleRep
