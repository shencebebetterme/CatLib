/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.TensorCategory.Semisimple.Criteria

@[expose] public section
open CatLib
/-!
# Jointly epimorphic families and rigid tensor products

Tensoring with an invertible object is an autoequivalence, so it preserves simple objects. In a
rigid category tensoring with any object preserves jointly epimorphic families.
-/

open CategoryTheory MonoidalCategory Limits

namespace CatLib.FusionCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A family of sets of morphisms into `X` is jointly epimorphic. -/
def IsJointlyEpi {ι : Type*} {L : ι → C} {X : C} (S : ∀ i, Set (L i ⟶ X)) : Prop :=
  ∀ ⦃Y : C⦄ (a b : X ⟶ Y), (∀ i, ∀ v ∈ S i, v ≫ a = v ≫ b) → a = b

theorem IsJointlyEpi.whiskerLeft [RigidCategory C] {ι : Type*} {L : ι → C} {X : C}
    {S : ∀ i, Set (L i ⟶ X)}
    (hS : IsJointlyEpi S) (W : C) {Y : C} {a b : W ⊗ X ⟶ Y}
    (h : ∀ i, ∀ v ∈ S i, W ◁ v ≫ a = W ◁ v ≫ b) : a = b := by
  refine ((tensorLeftAdjunction (ᘁW) W).homEquiv X Y).injective (hS _ _ fun Z v hv => ?_)
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  exact congrArg _ (h Z v hv)

theorem IsJointlyEpi.whiskerRight [RigidCategory C] {ι : Type*} {L : ι → C} {X : C}
    {S : ∀ i, Set (L i ⟶ X)}
    (hS : IsJointlyEpi S) (W : C) {Y : C} {a b : X ⊗ W ⟶ Y}
    (h : ∀ i, ∀ v ∈ S i, v ▷ W ≫ a = v ▷ W ≫ b) : a = b := by
  refine ((tensorRightAdjunction W Wᘁ).homEquiv X Y).injective (hS _ _ fun Z v hv => ?_)
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  exact congrArg _ (h Z v hv)

end CatLib.FusionCategory
