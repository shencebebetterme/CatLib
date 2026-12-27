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

The analytic argument in `CatLib.FusionCategory.Unitarity.Polar.Semisimple`
applies after choosing compatible C*-norms on the original daggers. The
counterexample comes from the twist on the integer lattice.
-/

universe v₁ u₁ v₂ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [DaggerLinear C] [IsCStarTensorCategory C] [IsSemisimpleCStarCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D] [IsCStarTensorCategory D]

/-- A linear monoidal equivalence from a semisimple C*-tensor category is monoidally isomorphic to
a unitary monoidal equivalence followed by a positive monoidal auto-equivalence. -/
private theorem exists_unitary_comp_positive (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    [F.IsEquivalence] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (P : D ⥤ D) (_ : P.Monoidal) (η : F ≅ G ⋙ P),
      IsUnitaryMonoidalEquivalence G ∧ IsPositiveMonoidalAutoequivalence P ∧
        NatTrans.IsMonoidal η.hom := by
  let := AdmitsCStarNorm.toCStarCategory C
  let := AdmitsCStarNorm.toCStarCategory D
  exact Unitary.polar_representatives (IsSemisimpleCStarCategory.semisimpleDagger C) F

/-- A tensor equivalence from a semisimple C*-tensor category to a C*-tensor
category factors as a unitary equivalence followed by a positive autoequivalence.
The positive factor can be essential.

The unitary factor reaches every object through a unitary isomorphism.
The lattice obstruction follows from asymmetry of the tensorator norms.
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
