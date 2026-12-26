/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.UnitaryIso
public import CatLib.TensorCategory.Functor.Equivalence
public import CatLib.TensorCategory.UnitaryModule

@[expose] public section
open CatLib
/-!
# Unitary monoidal equivalences

The equivalence is complex-linear, preserves the given dagger and has unitary
structure morphisms. Each object of the target must be unitarily isomorphic
to an object in its image.
-/

universe v₁ u₁ v₂ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory DaggerCategory

/-- An equivalence with a unitary monoidal structure and unitary representatives
of the essential image. -/
def IsUnitaryMonoidalEquivalence {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear ℂ D] [MonoidalCategory D] [DaggerCategory D] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] (F : D ⥤ C)
    [F.Monoidal] : Prop :=
  F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧ Unitary.IsUnitary F ∧ Unitary.UnitaryEssSurj F

/-- Local finiteness and positive squares in the target suffice to upgrade
ordinary essential surjectivity to unitary essential surjectivity. -/
theorem isUnitaryMonoidalEquivalence_of_isEquivalence
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear ℂ C] [Linear ℂ D] [MonoidalCategory C] [MonoidalCategory D]
    [DaggerCategory C] [DaggerCategory D] [DaggerLinear D]
    [AdmitsLocallyFinite ℂ D] [PositiveDagger D] (G : C ⥤ D) [G.Monoidal]
    [G.IsEquivalence] [G.Additive] [G.Linear ℂ] (hG : Unitary.IsUnitary G) :
    IsUnitaryMonoidalEquivalence G :=
  ⟨inferInstance, inferInstance, inferInstance, hG, fun Y => ⟨G.objPreimage Y,
    exists_unitary_iso_of_isCStarPositive PositiveDagger.cstarPositive (G.objObjPreimageIso Y)⟩⟩

end CatLib.TensorCategory
