/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:33:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Twists and central structures

A twist θ balances the double braiding. A central structure on F : C ⥤ D
lifts F to a braided functor C ⥤ Z(D).
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- A twist on `C` is a natural automorphism of the identity whose value on a
tensor product is determined by its values on the factors and their double braiding. -/
structure BraidingTwist (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The natural automorphism with components θ_X. -/
  θ : 𝟭 C ≅ 𝟭 C
  /-- The balancing identity (8.32). -/
  tensor (X Y : C) : θ.hom.app (X ⊗ Y) =
    (doubleBraiding X Y).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)

/-- A twist `t` is ribbon when the component on the book's left dual agrees with
the mate of the component on `X`. Mathlib calls this dual `Xᘁ`. -/
def BraidingTwist.IsRibbon [RigidCategory C] (t : BraidingTwist C) : Prop :=
  ∀ X : C, rightAdjointMate (t.θ.hom.app X) = t.θ.hom.app (Xᘁ)

/-- The canonical monoidal functor from a braided category `C` to its center
preserves the braiding on the nose after the tensor constraints (8.6.1). -/
noncomputable instance centerOfBraided_preservesBraiding : (Center.ofBraided C).Braided where
  braided X Y := by
    apply Center.ext
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    simp

/-- On the canonical lift of a braided category into its center, every
central morphism is determined by its underlying map. -/
def centerOfBraidedFullyFaithful : (Center.ofBraided C).FullyFaithful where
  preimage f := f.f

/-- A central structure on a monoidal functor `F : C ⥤ D` consists of a braided
lift to the Drinfeld center of `D` and a monoidal comparison with `F`. -/
structure CentralStructure {D : Type*} [Category* D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] where
  /-- The chosen lift of `F` to the center. -/
  lift : C ⥤ Center D
  /-- The lift preserves the tensor and braiding. -/
  [braided : lift.Braided]
  /-- Forgetting the half-braiding recovers `F` up to natural isomorphism. -/
  compare : lift ⋙ Center.forget D ≅ F
  /-- The comparison respects the tensor constraints. -/
  [monoidal : NatTrans.IsMonoidal compare.hom]

attribute [instance] CentralStructure.braided CentralStructure.monoidal

end CatLib
