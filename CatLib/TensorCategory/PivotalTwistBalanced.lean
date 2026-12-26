/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The twist of a braided pivotal category satisfies the balancing axiom.
-/
public import CatLib.TensorCategory.TwistedPairing
public import CatLib.TensorCategory.PivotalTwist

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # The twist of a braided pivotal category is balanced -/

open CategoryTheory MonoidalCategory BraidedCategory
open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe v u

namespace CatLib.TensorCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalStructure C]

/-- The twist of a braided pivotal category followed by the Drinfeld morphism is the pivotal
structure: `u_X ∘ θ_X = ψ_X`. -/
theorem pivotalTwist_hom_app_comp_drinfeldMorphism (X : C) :
    (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X ≫ drinfeldMorphism X =
      (ChosenPivotal.pivotalIso X).hom := by
  simp [pivotalTwist]

/-- The twist of a braided pivotal category is a twist: it satisfies the balancing axiom
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. -/
theorem isTwist_pivotalTwist : IsTwist (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  isTwist_of_comp_drinfeldMorphism_tensor _ fun X Y => by
    rw [pivotalTwist_hom_app_comp_drinfeldMorphism, pivotalTwist_hom_app_comp_drinfeldMorphism,
      pivotalTwist_hom_app_comp_drinfeldMorphism, ChosenPivotal.pivotalIso_tensor]

end CatLib.TensorCategory
