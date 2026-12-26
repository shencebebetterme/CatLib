/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Unitarity.Lifting.LatticeExample
public import CatLib.FusionCategory.Unitarity.Lifting.Polar

@[expose] public section
open CatLib
/-!
# Proof of the polar decomposition of monoidal equivalences of semisimple C*-tensor categories

The categorified polar decomposition is in `CatLib.FusionCategory/Lemmas/CatLib.TensorCategory/Unitarise/Polar.lean`, the
example with a positive factor that cannot be removed in
`CatLib.FusionCategory/Lemmas/CatLib.TensorCategory/Unitarise/LatticeExample.lean`.
-/

universe v₁ u₁ v₂ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [DaggerLinear C] [IsCStarTensorCategory C] [IsSemisimpleCStarCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D] [DaggerLinear D] [IsCStarTensorCategory D] [IsSemisimpleCStarCategory D]

/-- A linear monoidal equivalence of semisimple C*-tensor categories is monoidally isomorphic to
a unitary monoidal equivalence followed by a positive monoidal auto-equivalence. -/
private theorem exists_unitary_comp_positive (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    [F.IsEquivalence] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (P : D ⥤ D) (_ : P.Monoidal) (η : F ≅ G ⋙ P),
      IsUnitaryMonoidalEquivalence G ∧ IsPositiveMonoidalAutoequivalence P ∧
        NatTrans.IsMonoidal η.hom := by
  have := IsSemisimpleCStarCategory.isLocallyFinite C
  have := IsSemisimpleCStarCategory.isLocallyFinite D
  have := IsSemisimpleCStarCategory.isSemisimple C
  have := IsSemisimpleCStarCategory.isSemisimple D
  have : MonoidalPreadditive D := IsCStarTensorCategory.monoidalPreadditive
  have : MonoidalLinear ℂ D := IsCStarTensorCategory.monoidalLinear
  obtain ⟨U, hU, p, i, hUa, hUl, hUe, hu, hp, hi⟩ :=
    exists_iso_unitary_comp_twist (C := C) (D := D)
      UnitaryMonoidalCategory.tensor_dagger UnitaryMonoidalCategory.tensor_dagger
      UnitaryMonoidalCategory.dagger_associator UnitaryMonoidalCategory.dagger_associator
      UnitaryMonoidalCategory.dagger_leftUnitor UnitaryMonoidalCategory.dagger_leftUnitor F
  refine ⟨U, hU, p.functor, p.monoidal, i,
    isUnitaryMonoidalEquivalence_of_isEquivalence U hu,
    ⟨p.monoidal, hp, Iso.refl _, ?_⟩, hi⟩
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 p.functor))

/-- Semisimple C*-tensor categories are unitarily equivalent when tensor equivalent; an
equivalence factors as a unitary one followed by a positive one, which cannot be omitted.

Route: Corollary cor:polarsemisimple is Theorem thm:functorstep1 and Proposition
prop:replacefunctor, here `exists_iso_unitary_comp_twist`, which uses
`exists_isDaggerFunctor_conjFunctor` for the latter. The polar decomposition of Corollary
cor:polarnatural is `dagger_μ_comp_polarTwist_symm`, the positive square roots of Propositions
prop:naturaltrafopolar and prop:trick are `comp_fcalc_eq_fcalc_comp` and `fcalc_twoCocycle`. Their
existence, cited from Ghez, Lima and Roberts (Corollary 2.7), is `exists_eq_comp_dagger_rt`, by the
functional calculus in finite-dimensional endomorphism algebras.
Departure: the cocycle identity is proved for the extension of `μ ≫ μ†` first and passes to its
square root by the functional calculus. The remark on positive auto-equivalences is
`exists_semisimpleCStarTensor_equivalence_not_unitary`: instead of citing the second cohomology
of the group, the absolute value of a twist isomorphic to a unitary functor is shown symmetric.
-/
theorem semisimpleCStarTensor_polarDecomposition_proved :
    (∀ (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence],
      ∃ (G : C ⥤ D) (_ : G.Monoidal) (P : D ⥤ D) (_ : P.Monoidal) (η : F ≅ G ⋙ P),
        IsUnitaryMonoidalEquivalence G ∧ IsPositiveMonoidalAutoequivalence P ∧
          NatTrans.IsMonoidal η.hom) ∧
    (∃ (C' : Type 1) (_ : Category.{0} C') (_ : Preadditive C') (_ : Linear ℂ C')
        (_ : MonoidalCategory C') (_ : DaggerCategory C') (_ : DaggerLinear C'),
      IsCStarTensorCategory C' ∧ IsSemisimpleCStarCategory C' ∧ AdmitsTensor ℂ C' ∧
        Infinite (SimpleClass C') ∧
        ∃ (F : C' ⥤ C') (_ : F.Monoidal), IsFaithfulExactLinear ℂ F ∧ F.IsEquivalence ∧
          ∀ (G : C' ⥤ C') [G.Monoidal] (η : F ≅ G),
            IsUnitaryMonoidalEquivalence G → ¬ NatTrans.IsMonoidal η.hom) ∧
    (IsTensorEquivalent ℂ C D →
      ∃ (G : C ⥤ D) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G) := by
  refine ⟨fun F _ _ _ _ => exists_unitary_comp_positive F,
    exists_semisimpleCStarTensor_equivalence_not_unitary, ?_⟩
  rintro ⟨F, hm, ⟨ha, hl, -, -, -⟩, he⟩
  obtain ⟨G, hG, P, hP, η, h, -, -⟩ := exists_unitary_comp_positive F
  exact ⟨G, hG, h⟩

end CatLib.TensorCategory
