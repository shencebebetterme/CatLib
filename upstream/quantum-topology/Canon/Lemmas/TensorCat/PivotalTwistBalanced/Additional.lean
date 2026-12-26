/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.PivotalTwistBalanced.
-/
module
/-
The twist of a braided pivotal category satisfies the balancing axiom.
-/
public import Canon.Lemmas.TensorCat.PivotalTwistBalanced
public import Canon.Lemmas.TensorCat.TwistedPairing.Additional

@[expose] public section
/-! # The twist of a braided pivotal category is balanced -/

open CategoryTheory MonoidalCategory BraidedCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace TensorCat

/-- The inverse of a twist is a twist for the reverse braiding `c_{Y,X}⁻¹`: from
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` it follows that
`θ_{X ⊗ Y}⁻¹ = (θ_X⁻¹ ⊗ θ_Y⁻¹) ∘ c_{X,Y}⁻¹ ∘ c_{Y,X}⁻¹`. -/
theorem IsTwist.symm_reverseBraiding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) :
    @IsTwist C _ _ (reverseBraiding C) θ.symm := fun X Y => by
  change θ.inv.app (X ⊗ Y) = (β_ Y X).inv ≫ (β_ X Y).inv ≫ (θ.inv.app X ⊗ₘ θ.inv.app Y)
  rw [← cancel_mono (θ.hom.app (X ⊗ Y)), Iso.inv_hom_id_app, h X Y]
  simp only [Category.assoc, Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
  simp

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

end TensorCat
