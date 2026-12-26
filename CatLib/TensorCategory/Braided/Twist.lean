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

/-- Balancing expressed on an automorphism of the identity, before bundling it
as a twist. -/
abbrev TensorCategory.IsTwist (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  ∀ X Y : C, θ.hom.app (X ⊗ Y) =
    (doubleBraiding X Y).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)

/-- The tensor law written in terms of the two individual crossings. -/
theorem TensorCategory.IsTwist.app_tensor {θ : 𝟭 C ≅ 𝟭 C} (h : TensorCategory.IsTwist θ)
    (X Y : C) : θ.hom.app (X ⊗ Y) =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) :=
  (h X Y).trans (Category.assoc _ _ _)

/-- A twist on `C` is a natural automorphism of the identity whose value on a
tensor product is determined by its values on the factors and their double braiding. -/
structure BraidingTwist (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The natural automorphism with components θ_X. -/
  θ : 𝟭 C ≅ 𝟭 C
  /-- The balancing identity (8.32). -/
  tensor : TensorCategory.IsTwist θ

/-- Compatibility of a natural automorphism with the specified right duals. -/
def DualCompatible [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  ∀ X : C, rightAdjointMate (θ.hom.app X) = θ.hom.app (Xᘁ)

/-- The two laws for an unbundled ribbon twist. -/
def TensorCategory.IsRibbon [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  TensorCategory.IsTwist θ ∧ DualCompatible θ

/-- A twist `t` is ribbon when the component on the book's left dual agrees with
the mate of the component on `X`. Mathlib calls this dual `Xᘁ`. -/
def BraidingTwist.IsRibbon [RightRigidCategory C] (t : BraidingTwist C) : Prop :=
  DualCompatible t.θ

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

namespace FusionCenter

/-- The balancing identity already normalizes the twist on the tensor unit. -/
theorem twist_tensorUnit {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (t : BraidingTwist D) : t.θ.hom.app (𝟙_ D) = 𝟙 _ := by
  let f := t.θ.hom.app (𝟙_ D)
  let u := (λ_ (𝟙_ D)).hom
  have : IsIso f := inferInstanceAs (IsIso (t.θ.hom.app _))
  have : IsIso u := inferInstanceAs (IsIso (λ_ (𝟙_ D)).hom)
  have db : (doubleBraiding (𝟙_ D) (𝟙_ D)).hom = 𝟙 _ := by
    simp [doubleBraiding, unitors_inv_equal]
  have h := t.θ.hom.naturality u
  change u ≫ f = t.θ.hom.app (𝟙_ D ⊗ 𝟙_ D) ≫ u at h
  rw [t.tensor, db, Category.id_comp, tensorHom_def, Category.assoc] at h
  change u ≫ f = (f ▷ 𝟙_ D) ≫ ((𝟙_ D) ◁ f) ≫ (λ_ _).hom at h
  rw [leftUnitor_naturality] at h
  apply (whiskerRight_iff _ _).mp
  rw [id_whiskerRight]
  apply (cancel_mono u).mp
  apply (cancel_mono f).mp
  simpa [Category.assoc] using h.symm

end FusionCenter

/-- Balancing forces the twist on the tensor unit to be the identity. -/
theorem TensorCategory.IsTwist.app_unit {θ : 𝟭 C ≅ 𝟭 C} (h : TensorCategory.IsTwist θ) :
    θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) :=
  FusionCenter.twist_tensorUnit ⟨θ, h⟩

end CatLib
