/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, TensorCat.Unitary.CStarTensor.
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:26:20 +08:00
-/
module
public import CatLib.FusionCategory.Unitarity.Linear.CStarTensor

@[expose] public section
open CatLib
/-! # C*-tensor categories and positive monoidal auto-equivalences -/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory DaggerCategory Filter Topology

section Category

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] [DaggerLinear C]

/-- A monoidal dagger category over `ℂ` is a **C*-tensor category** when it is a C*-category, its
tensor product is bilinear on morphisms, `(f ⊗ g)† = f† ⊗ g†`, and the associator and the two
unitors are unitary. Neither duals nor a simple unit object are part of the notion.

See more: reutter-uniqueness-unitary-structure p.6
Convention: as on the cited page, rigidity and simplicity of the unit are separate properties, which some sources include in the notion. -/
class IsCStarTensorCategory [MonoidalCategory C] : Prop extends AdmitsCStarNorm C, UnitaryMonoidalCategory C where
  monoidalPreadditive : MonoidalPreadditive C
  monoidalLinear : @MonoidalLinear ℂ _ C _ _ _ _ monoidalPreadditive

omit [DaggerLinear C] in
/-- Forget the choice of a compatible norm on the given monoidal dagger. -/
theorem IsCStarTensorCategory.ofExisting [MonoidalCategory C]
    [AdmitsCStarNorm C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [UnitaryMonoidalCategory C] : IsCStarTensorCategory C where
  monoidalPreadditive := inferInstance
  monoidalLinear := inferInstance

end Category

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D] [DaggerLinear D]

/-- A monoidal functor `P` from a C*-tensor category `D` to itself is a **positive monoidal
auto-equivalence** when it is monoidally naturally isomorphic to a monoidal functor `(id, p)`:
the identity functor with some monoidal structure whose isomorphisms
`p X Y : X ⊗ Y ⟶ X ⊗ Y` are all positive, of the form `g† ∘ g`. Such a `P` is in particular an
equivalence of categories.

See more: reutter-uniqueness-unitary-structure p.8
Convention: `p X Y` is the structure map from `F X ⊗ F Y` to `F (X ⊗ Y)`; the source's goes the other way, and an invertible morphism is positive exactly when its inverse is. -/
def IsPositiveMonoidalAutoequivalence (P : D ⥤ D) [P.Monoidal] : Prop :=
  ∃ M : (𝟭 D).Monoidal,
    (∀ X Y : D, ∃ g : X ⊗ Y ⟶ X ⊗ Y,
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 D) M.toLaxMonoidal X Y = g ≫ dagger g) ∧
    ∃ η : P ≅ 𝟭 D, @NatTrans.IsMonoidal _ _ _ _ _ _ P (𝟭 D) η.hom _ M.toLaxMonoidal

end CatLib.TensorCategory
