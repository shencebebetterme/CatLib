/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:56:02 +08:00
-/
import CatLib.GroupTheory.CategoricalGroupCohomology

open CatLib

universe u
variable {G H A B : Type u} [Group G] [Group H] [CommGroup A] [CommGroup B]
  {ρ : G →* MulAut A} {σ : H →* MulAut B}
  {ω : G → G → G → A} {η : H → H → H → B}
  (hω : IsTwistedThreeCocycle ρ ω) (hη : IsTwistedThreeCocycle σ η)

example (f : G →* H) :
    CoefficientTransport.pullback σ f 3 hη.cohomologyClass =
      (hη.comap f).cohomologyClass :=
  CoefficientTransport.pullback_three f hη

example (f : G ≃* H) (φ : A ≃* B) (he : ∀ g a, φ (ρ g a) = σ (f g) (φ a)) :
    CoefficientTransport.cohomology (σ := ρ) (τ := σ.comp f.toMonoidHom) φ he 3
        hω.cohomologyClass = CoefficientTransport.pullback σ f.toMonoidHom 3 hη.cohomologyClass ↔
      ∃ j : G → G → B, ∀ a b c, φ (ω a b c) =
        η (f a) (f b) (f c) * twistedCoboundary (σ.comp f.toMonoidHom) j a b c :=
  hω.pushforward_eq_pullback_iff hη f φ he

example :
    EquivalentCategoricalGroupClasses ρ σ hω.cohomologyClass hη.cohomologyClass ↔
      ∃ (f : G ≃* H) (φ : A ≃* B), (∀ g a, φ (ρ g a) = σ (f g) (φ a)) ∧
        ∃ j : G → G → B, ∀ a b c, φ (ω a b c) =
          η (f a) (f b) (f c) * twistedCoboundary (σ.comp f.toMonoidHom) j a b c :=
  hω.equivalentCategoricalGroupClasses_iff hη

#print axioms IsTwistedThreeCocycle.comap
#print axioms CoefficientTransport.pullback_three
#print axioms IsTwistedThreeCocycle.pushforward_eq_pullback_iff
#print axioms IsTwistedThreeCocycle.equivalentCategoricalGroupClasses_iff
