/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:24:03 +08:00
-/
import CatLib.FusionCategory.Morita.BimoduleAutomorphisms

/-! # Computing bimodule symmetries by central translation -/

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction CatLib
open CatLib.FiniteSemisimpleBimoduleCategory
open scoped MonoidalLeftAction
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule
noncomputable section
universe u
variable {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)

example (T : BimoduleFunctor C D M.carrier M.carrier) : T.toFunctor.Additive := by
  let := Abelian.hasFiniteBiproducts (C := C)
  let (m : M.carrier) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  exact T.toModuleFunctor.additiveOfAction

example : M.toRelativeCenter.IsEquivalence := inferInstance

example (Z : Center C) (m : M.carrier) :
    (M.centralEndofunctor.obj Z).unmop.toFunctor.obj m = Z.1 ⊙ₗ m := rfl

example {Z : Center C} (z : IsTensorInvertible Z) :
    ∃ T : BimoduleCategoryEquivalence C D M.carrier M.carrier,
      T.functor = (M.centralEndofunctor.obj Z).unmop := M.centralEndofunctor_equivalence z

variable [IsAlgClosed k] [CharZero k] (h : M.HasInverse)

example : (Skeleton (Center C))ˣ ≃* (Skeleton (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ)ˣ :=
  h.bimoduleAutomorphismEquiv

example (T : BimoduleCategoryEquivalence C D M.carrier M.carrier) :
    ∃ Z : Center C, IsTensorInvertible Z ∧
      Nonempty ((M.centralEndofunctor.obj Z).unmop ≅ T.functor) :=
  h.exists_invertible_translation T

#print axioms ModuleFunctor.additiveOfAction
#print axioms BimoduleFunctor.invertible_iff_equivalence
#print axioms bimoduleRelativeEquivalence
#print axioms HasInverse.bimoduleEndEquivalence
#print axioms HasInverse.bimoduleAutomorphismEquiv
#print axioms HasInverse.existsUnique_central_map
#print axioms HasInverse.central_iso_iff
#print axioms HasInverse.exists_central_translation
#print axioms HasInverse.exists_invertible_translation
#print axioms centralEndofunctor_equivalence
