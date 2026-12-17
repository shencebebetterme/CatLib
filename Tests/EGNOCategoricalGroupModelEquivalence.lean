/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:59:11 +08:00
-/
import CatLib.CategoryTheory.Monoidal.CategoricalGroupModelEquivalence

open CategoryTheory CatLib CatLib.CategoricalGroupModel

universe u
variable {G H A B : Type u} [Group G] [Group H] [CommGroup A] [CommGroup B]
  {ρ : G →* MulAut A} {σ : H →* MulAut B}
  {ω : G → G → G → A} {η : H → H → H → B}
  (hω : IsTwistedThreeCocycle ρ ω) (hη : IsTwistedThreeCocycle σ η)

example (F : CategoricalGroupModel ρ ω hω ⥤ CategoricalGroupModel σ η hη)
    [F.Monoidal] (g : G) (a : A) :
    coefficientHom F (ρ g a) = σ (degreeHom F g) (coefficientHom F a) :=
  coefficientHom_equivariant F g a

example :
    (∃ E : CategoricalGroupModel ρ ω hω ≌ CategoricalGroupModel σ η hη,
      Nonempty E.functor.Monoidal) ↔
      EquivalentCategoricalGroupClasses ρ σ hω.cohomologyClass hη.cohomologyClass :=
  CategoricalGroupModel.equivalent_iff hω hη

example (E : CategoricalGroupModel ρ ω hω ≌ CategoricalGroupModel σ η hη)
    [E.functor.Monoidal] :
    ∃ (f : G ≃* H) (φ : A ≃* B), (∀ g a, φ (ρ g a) = σ (f g) (φ a)) ∧
      ∃ j : G → G → B, ∀ a b c, φ (ω a b c) =
        η (f a) (f b) (f c) * twistedCoboundary (σ.comp f.toMonoidHom) j a b c :=
  (hω.equivalentCategoricalGroupClasses_iff hη).mp
    (equivalentClasses_of_equivalence hω hη E)

#print axioms CatLib.CategoricalGroupModel.coefficientAt_eq
#print axioms CatLib.CategoricalGroupModel.map_scalar
#print axioms CatLib.CategoricalGroupModel.coefficientHom_equivariant
#print axioms CatLib.CategoricalGroupModel.eq_functor
#print axioms CatLib.CategoricalGroupModel.tensorator_gauge
#print axioms CatLib.CategoricalGroupModel.equivalentClasses_of_equivalence
#print axioms CatLib.CategoricalGroupModel.equivalent_iff
