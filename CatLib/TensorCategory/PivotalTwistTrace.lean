/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.PivotalTwistBalanced
public import CatLib.TensorCategory.RibbonOfSpherical
public import CatLib.TensorCategory.TwistedPairing
public import CatLib.TensorCategory.PivotalTwist

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The traces of a braided pivotal category and its twist

Let `C` be a braided pivotal category and `θ = CatLib.TensorCategory.pivotalTwist C` its twist. The left
duality of `X` that `θ` determines (`CatLib.TensorCategory.twistedPairing θ X`) is the one given by the
pivotal structure: the pivotal isomorphism `X ≅ Xᘁᘁ` is the comparison of the two right duals
`X` and `Xᘁᘁ` of `Xᘁ`. Hence the left and right traces of `CatLib.TensorCategory.Pivotal.IteratedTrace` for the
twisted pairing are the left and right traces of the pivotal structure
(`CatLib.TensorCategory.leftTrace_twistedPairing_pivotalTwist`,
`CatLib.TensorCategory.rightTrace_twistedPairing_pivotalTwist`).

Consequently, in a semisimple tensor category with split simple objects, if the pivotal
structure is spherical and `θ` is a twist, then `θ` is a ribbon structure
(`CatLib.TensorCategory.isRibbon_pivotalTwist_of_isTwist`).
-/

open CategoryTheory MonoidalCategory
open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe w v u

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalStructure C]

/-- The pivotal isomorphism of a braided pivotal category is the comparison of the two right
duals `X` and `Xᘁᘁ` of `Xᘁ`, where `X` is made a right dual of `Xᘁ` by the pairing twisted by
the twist of the pivotal structure. -/
theorem pivotalIso_eq_isoOfLeftDualPairing (X : C) :
    ChosenPivotal.pivotalIso X =
      ChosenPivotal.isoOfLeftDualPairing (twistedPairing (pivotalTwist C
        pivotalIso pivotalIso_naturality) X) := by
  ext
  rw [← twist_comp_drinfeldMorphism]
  exact (pivotalTwist_hom_app_comp_drinfeldMorphism C X).symm

/-- The left trace for the left duality determined by the twist of a braided pivotal category
is the left trace of the pivotal structure. -/
theorem leftTrace_twistedPairing_pivotalTwist {X : C} (f : X ⟶ X) :
    @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing (pivotalTwist C
      pivotalIso pivotalIso_naturality) X) f =
      ChosenPivotal.rightTrace f := by
  have h : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁
      (ChosenPivotal.isoOfLeftDualPairing (twistedPairing (pivotalTwist C
        pivotalIso pivotalIso_naturality) X)).inv =
      @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (twistedPairing (pivotalTwist C
        pivotalIso pivotalIso_naturality) X) :=
    ChosenPivotal.coevaluation_comp_whiskerLeft_rightDualIso_inv _ _
  simp only [ChosenPivotal.rightTrace_formula, inverseQuantumTrace, Pivotal.leftTrace]
  rw [pivotalIso_eq_isoOfLeftDualPairing, ← h]
  simp

/-- The right trace for the left duality determined by the twist of a braided pivotal category
is the right trace of the pivotal structure. -/
theorem rightTrace_twistedPairing_pivotalTwist {X : C} (f : X ⟶ X) :
    @Pivotal.rightTrace C _ _ X Xᘁ _ (twistedPairing (pivotalTwist C
      pivotalIso pivotalIso_naturality) X) f =
      ChosenPivotal.leftTrace f := by
  simp only [ChosenPivotal.leftTrace_formula, quantumTraceToDoubleDual, leftQuantumTrace, Pivotal.rightTrace]
  rw [pivotalIso_eq_isoOfLeftDualPairing, comp_whiskerRight, Category.assoc,
    ChosenPivotal.isoOfLeftDualPairing_hom_evaluation]

/-- In a braided semisimple tensor category with a spherical structure whose simple objects
have scalar endomorphisms, the twist of the spherical structure, once it is known to satisfy
the twist axiom, is a ribbon structure. -/
theorem isRibbon_pivotalTwist_of_isTwist (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [AdmitsTensor k C] [HasSimpleBiproducts C] [TraceSpherical C] (hθ : IsTwist (pivotalTwist C
      pivotalIso pivotalIso_naturality))
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  hθ.isRibbon_of_leftTrace_id_eq k hsplit fun X _ => by
    rw [leftTrace_twistedPairing_pivotalTwist, ← ChosenPivotal.trace_eq, ribbonDim,
      ribbonTrace_eq_rightTrace, rightTrace_twistedPairing_pivotalTwist]

end CatLib.TensorCategory
