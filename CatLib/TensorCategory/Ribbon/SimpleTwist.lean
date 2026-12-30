/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:34:56 +08:00
-/
module

public import CatLib.TensorCategory.Braided.Twist
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-! # Testing balancing and duality on simple objects

These reductions use finite semisimplicity object by object. They do not
require a finite number of simples or a splitting field.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    (ss : ∀ X : C, IsFiniteSemisimple X) {θ : 𝟭 C ≅ 𝟭 C}

include ss in
/-- Duality on simple representatives implies duality on all objects. -/
theorem DualCompatible.of_simple [RightRigidCategory C]
    (h : ∀ i : SimpleClass C, rightAdjointMate (θ.hom.app i.rep) =
      θ.hom.app (i.repᘁ)) : DualCompatible θ := by
  intro X
  obtain ⟨f, hf⟩ := (rightAdjointMateEquiv X X).surjective (θ.hom.app (Xᘁ))
  rw [rightAdjointMateEquiv_apply] at hf
  suffices θ.hom.app X = f by rw [this, hf]
  apply Semisimple.map_ext_simple (𝟭 C) (ss X)
  intro i a
  rw [θ.hom.naturality a]
  apply (rightAdjointMateEquiv i.rep X).injective
  rw [rightAdjointMateEquiv_apply, rightAdjointMateEquiv_apply, comp_rightAdjointMate,
    comp_rightAdjointMate, hf, h]
  exact θ.hom.naturality (rightAdjointMate a)

include ss in
/-- The two natural transformations in the balancing identity agree as
soon as they agree on pairs of simple representatives. -/
theorem TensorCategory.isTwist_of_simple_pairs [MonoidalPreadditive C] [BraidedCategory C]
    (h : ∀ i j : SimpleClass C, θ.hom.app (i.rep ⊗ j.rep) =
      (doubleBraiding i.rep j.rep).hom ≫ (θ.hom.app i.rep ⊗ₘ θ.hom.app j.rep)) :
    TensorCategory.IsTwist θ := by
  intro X Y
  apply Semisimple.map_ext_simple (tensorRight Y) (ss X)
  intro i f
  apply Semisimple.map_ext_simple (tensorLeft i.rep) (ss Y)
  intro j g
  change i.rep ◁ g ≫ f ▷ Y ≫ _ = i.rep ◁ g ≫ f ▷ Y ≫ _
  rw [← Category.assoc, ← tensorHom_def', ← Category.assoc, ← tensorHom_def']
  have nat : (f ⊗ₘ g) ≫ (doubleBraiding X Y).hom =
      (doubleBraiding i.rep j.rep).hom ≫ (f ⊗ₘ g) := by
    change (f ⊗ₘ g) ≫ (β_ _ _).hom ≫ (β_ _ _).hom =
      ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ _
    rw [← Category.assoc, braiding_naturality, Category.assoc, braiding_naturality,
      Category.assoc]
  have tn {A B : C} (a : A ⟶ B) : a ≫ θ.hom.app B = θ.hom.app A ≫ a :=
    θ.hom.naturality a
  rw [tn, h, Category.assoc, ← Category.assoc (f ⊗ₘ g), nat, Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tn f, tn g]

end CatLib
