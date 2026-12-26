/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:29:11 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FormalAssociator

/-! # Simultaneous formal deformations of the three monoidal constraints

The objects, tensor bifunctor and unit object stay fixed. Associativity
and both unit constraints vary, and all three must be natural on arbitrary
power series. The gauge includes the formal isomorphism on the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory FormalSeries
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- A formal deformation including the two unitors. -/
structure FormalMonoidal extends FormalAssociator C where
  left : ∀ X : FormalSeries C, 𝟙_ _ ⊗ X ≅ X
  right : ∀ X : FormalSeries C, X ⊗ 𝟙_ _ ≅ X
  left_zero : ∀ X, coeff (left X).hom 0 = (λ_ X.obj).hom
  right_zero : ∀ X, coeff (right X).hom 0 = (ρ_ X.obj).hom
  left_natural : ∀ {X Y} (f : X ⟶ Y), 𝟙_ _ ◁ f ≫ (left Y).hom = (left X).hom ≫ f
  right_natural : ∀ {X Y} (f : X ⟶ Y), f ▷ 𝟙_ _ ≫ (right Y).hom = (right X).hom ≫ f
  triangle : ∀ X Y, (iso X (𝟙_ _) Y).hom ≫ X ◁ (left Y).hom = (right X).hom ▷ Y

namespace FormalMonoidal

/-- Original associator and unitors, as constant series. -/
def trivial : FormalMonoidal C where
  toFormalAssociator := FormalAssociator.trivial C
  left X := λ_ X
  right X := ρ_ X
  left_zero _ := rfl
  right_zero _ := rfl
  left_natural := leftUnitor_naturality
  right_natural := rightUnitor_naturality
  triangle X Y := MonoidalCategory.triangle X Y

variable {C}

/-- A gauge for the associator together with a compatible unit comparison.
Both comparisons must reduce to identities. -/
structure Gauge (x y : FormalMonoidal C) extends
    FormalAssociator.Gauge x.toFormalAssociator y.toFormalAssociator where
  unit : 𝟙_ (FormalSeries C) ≅ 𝟙_ (FormalSeries C)
  unit_zero : coeff unit.hom 0 = 𝟙 (𝟙_ C)
  left : ∀ X, (y.left X).hom =
    unit.hom ▷ X ≫ (iso.hom.app (𝟙_ _)).app X ≫ (x.left X).hom
  right : ∀ X, (y.right X).hom =
    X ◁ unit.hom ≫ (iso.hom.app X).app (𝟙_ _) ≫ (x.right X).hom

end FormalMonoidal
end CatLib.DavydovYetter
