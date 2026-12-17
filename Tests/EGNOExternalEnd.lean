/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:50:07 +08:00
-/
import CatLib.CategoryTheory.Abelian.ExternalEnd

/-! EGNO Proposition 1.8.15. Check the canonical algebra equivalence for a
single source category, with separate object, morphism and scalar universes. -/

noncomputable section

open CatLib CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
  (F G : C ⥤ ModuleCat.{w} k)
  [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]
  [G.Additive] [G.Linear k] [PreservesFiniteLimits G] [∀ X, FiniteDimensional k (G.obj X)]

example : End F ⊗[k] End G ≃ₐ[k] End (F ⊠ G) :=
  externalEndAlgEquiv k F G

example (a : End F) (b : End G) (X Y : C) :
    (externalEndAlgEquiv k F G (a ⊗ₜ[k] b)).asHom.app (X, Y) =
      a.asHom.app X ⊗ₘ b.asHom.app Y := by
  simp

example (a : End F) (b : End G) {X Y : C} (x : F.obj X) (y : G.obj Y) :
    ((externalEndAlgEquiv k F G (a ⊗ₜ[k] b)).asHom.app (X, Y)).hom (x ⊗ₜ[k] y) =
      (a.asHom.app X).hom x ⊗ₜ[k] (b.asHom.app Y).hom y :=
  externalEndAlgEquiv_tmul_apply k F G a b x y

#print axioms CatLib.externalEndAlgHom
#print axioms CatLib.externalEndAlgHom_tmul_app
#print axioms CatLib.endEvaluation_bijective
#print axioms CatLib.externalEndEvaluation_injective
#print axioms CatLib.externalEndEvaluation_comp
#print axioms CatLib.externalEndAlgHom_bijective_of_represented
#print axioms CatLib.externalEndAlgEquiv
#print axioms CatLib.externalEndAlgEquiv_tmul_app
#print axioms CatLib.externalEndAlgEquiv_tmul_apply
