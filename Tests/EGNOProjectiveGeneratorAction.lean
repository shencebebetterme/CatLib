/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:32:43 +08:00
-/
import CatLib.RepresentationTheory.Projective.GeneratorAction

open CatLib CatLib.ProjectiveRep
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction TensorProduct

#check columnComparison_isIso
#check homFunctorLineator
#check homFunctorLeftLinear
#check homModuleEquivalence

universe u v w
variable {k : Type u} [Field k] {G : Type v} [Group G] {H : Subgroup G}
    (ψ : H → H → kˣ) {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction (FDRep k G) M] [LinearModuleCategory (FDRep k G) M k]
    (U : M) (t : Module.Basis H k (U ⟶ U))
    (one : t 1 = 𝟙 U) (mul : ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h))
    (c : ∀ V : FDRep k G, V →ₗ[k] (U ⟶ V ⊙ₗ U))
    (natural : ∀ {V W : FDRep k G} (p : V ⟶ W) (v : V), c V v ≫ p ⊵ₗ U = c W (p.hom.hom.hom v))
    (assoc : ∀ (V W : FDRep k G) (v : V) (w : W),
      c (V ⊗ W) (v ⊗ₜ[k] w) ≫ (αₗ V W U).hom = c V v ≫ V ⊴ₗ c W w)
    (unit : c (𝟙_ (FDRep k G)) (1 : k) ≫ (λₗ[FDRep k G] U).hom = 𝟙 U)
    (covariance : ∀ (g : H) (V : FDRep k G) (v : V),
      t g ≫ c V v = c V (V.ρ g.val v) ≫ V ⊴ₗ t g)
    (split : ∀ V : FDRep k G, ∃ r : Fin (Module.finrank k V) → (V ⊙ₗ U ⟶ U),
      (∀ (v : V) i, c V v ≫ r i = (Module.finBasis k V).coord i v • 𝟙 U) ∧
      ∑ i, r i ≫ c V (Module.finBasis k V i) = 𝟙 _)

variable [Projective U] (sep : IsSeparator U)

example (V : FDRep k G) (X : M) (v : V) (f : U ⟶ X) :
    let E := homModuleEquivalence ψ U t one mul c natural assoc unit covariance split sep
    (μₗ E.toFunctor V X).hom.hom (v ⊗ₜ[k] f) = c V v ≫ V ⊴ₗ f := rfl

example :
    (homModuleEquivalence ψ U t one mul c natural assoc unit covariance split sep).toFunctor.Linear k :=
  inferInstanceAs ((homFunctor ψ U t one mul).Linear k)

#print axioms CatLib.ProjectiveRep.columnMap_bijective
#print axioms CatLib.TensorPresentation.isIso_of_generator
#print axioms CatLib.ProjectiveRep.columnComparison_isIso
#print axioms CatLib.ProjectiveRep.homFunctorLeftLinear
#print axioms CatLib.ProjectiveRep.homModuleEquivalence
