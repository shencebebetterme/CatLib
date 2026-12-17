/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:27:45 +08:00
-/
import CatLib.RepresentationTheory.Projective.Generator

open CategoryTheory CatLib CatLib.ProjectiveRep

#check ProjectiveHom.exists_quotient
#check ProjectiveHom.realize_action
#check homFunctor
#check homFunctor_forget
#check homFunctor_isEquivalence
#check homEquivalence

universe u v w
variable {k : Type u} [Field k] {H : Type v} [Group H] (ψ : H → H → kˣ)
    {M : Type w} [Category.{u} M] [Abelian M] [Linear k M] [LocallyFinite k M]
    (U : M) [Projective U] (t : Module.Basis H k (U ⟶ U))
    (one : t 1 = 𝟙 U) (mul : ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h))

example (sep : IsSeparator U) : (homFunctor ψ U t one mul).IsEquivalence :=
  homFunctor_isEquivalence ψ U t one mul sep

example (sep : IsSeparator U) (X : M) (g : H) (f : U ⟶ X) :
    ((homEquivalence ψ U t one mul sep).functor.obj X).ρ g f = t g ≫ f := rfl

#print axioms CatLib.ProjectiveHom.exists_quotient
#print axioms CatLib.ProjectiveHom.realize_surjection
#print axioms CatLib.ProjectiveHom.exists_cover
#print axioms CatLib.ProjectiveHom.realize_action
#print axioms CatLib.ProjectiveRep.homFunctor_isEquivalence
#print axioms CatLib.ProjectiveRep.homEquivalence
