/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:58:44 +08:00
-/
import CatLib.CategoryTheory.Monoidal.CategoricalGroupModelFunctor

/-! The skeletal model and the forward construction of corrected EGNO 2.11.5. -/

open CategoryTheory MonoidalCategory CatLib CatLib.CategoricalGroupModel

variable {G H A B : Type*} [Group G] [Group H] [CommGroup A] [CommGroup B]
    {ρ : G →* MulAut A} {σ : H →* MulAut B} {ω : G → G → G → A} {η : H → H → H → B}
    (hω : IsTwistedThreeCocycle ρ ω) (hη : IsTwistedThreeCocycle σ η)

example : Skeletal (CategoricalGroupModel ρ ω hω) := skeletal hω
example : IsCategoricalGroup (CategoricalGroupModel ρ ω hω) := isCategoricalGroup hω
noncomputable example : RigidCategory (CategoricalGroupModel ρ ω hω) := inferInstance

example (X Y : CategoricalGroupModel ρ ω hω) (p : X ⟶ X) (q : Y ⟶ Y) :
    (p ⊗ₘ q).scalar = p.scalar * ρ X.degree q.scalar := rfl

example (f : G →* H) (φ : A →* B) :
    (functor hω hη f φ).IsEquivalence ↔ Function.Bijective f ∧ Function.Bijective φ :=
  isEquivalence_iff hω hη f φ

example (f : G →* H) (φ : A →* B) (compat : ∀ g a, φ (ρ g a) = σ (f g) (φ a))
    (j : G → G → B) (hj : ∀ a b c, φ (ω a b c) =
      η (f a) (f b) (f c) * twistedCoboundary (σ.comp f) j a b c) :
    Nonempty (functor hω hη f φ).Monoidal :=
  ⟨(gaugeCoreMonoidal hω hη f φ compat hj).toMonoidal⟩

example (f : G ≃* H) (φ : A ≃* B) (compat : ∀ g a, φ (ρ g a) = σ (f g) (φ a))
    (j : G → G → B) (hj : ∀ a b c, φ (ω a b c) =
      η (f a) (f b) (f c) * twistedCoboundary (σ.comp f.toMonoidHom) j a b c) :
    ∃ E : CategoricalGroupModel ρ ω hω ≌ CategoricalGroupModel σ η hη, Nonempty E.functor.Monoidal :=
  ⟨equivalence hω hη f φ, ⟨monoidalEquivalence hω hη f φ compat hj⟩⟩

#print axioms CatLib.CategoricalGroupModel.monoidalCategory
#print axioms CatLib.CategoricalGroupModel.rigidCategory
#print axioms CatLib.CategoricalGroupModel.isCategoricalGroup
#print axioms CatLib.CategoricalGroupModel.isEquivalence_iff
#print axioms CatLib.CategoricalGroupModel.gaugeCoreMonoidal
#print axioms CatLib.CategoricalGroupModel.monoidalEquivalence
