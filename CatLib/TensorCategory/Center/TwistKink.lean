/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The twist of the Drinfeld centre, computed in the underlying category as a kink of the
half-braiding.
-/
public import CatLib.TensorCategory.Center.PivotalCategory.Properties
public import CatLib.TensorCategory.TwistKink

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
/-!
# The twist of the Drinfeld centre as a kink of the half-braiding

The forgetful functor of the Drinfeld centre of `C` is strict monoidal, so it sends partial
traces to partial traces (`CatLib.TensorCategory.Center.forget_map_rightPartialTrace`,
`forget_map_leftPartialTrace`), for pairings in the centre and in `C` that correspond.

Let `C` be rigid and pivotal; the pivotal isomorphisms `Y ≅ Yᘁᘁ` of its centre are those of `C`
on the underlying objects (`CatLib.TensorCategory.Center.inducedPivotal`). Then the twist of
the centre (`CatLib.TensorCategory.pivotalTwist`), read in `C`, is a kink of the half-braiding:

* `CatLib.TensorCategory.Center.forget_map_pivotalTwist_hom_app`: the twist at `Y` is the right
  partial trace of the half-braiding of `Y` at its own underlying object;
* `CatLib.TensorCategory.Center.forget_map_pivotalTwist_inv_app`: the inverse of the twist is the
  left partial trace of the inverse half-braiding.

Both partial traces are taken in `C`, for the two-sided dual given by its pivotal structure.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe v u

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The forgetful functor of the Drinfeld centre sends a right partial trace to the right
partial trace in `C`, for pairings of the underlying objects whose coevaluation and evaluation
are the images of those of the centre. -/
theorem forget_map_rightPartialTrace (X X' : Center C) [ExactPairing X X']
    [ExactPairing X' X] [p : ExactPairing ((Center.forget C).obj X) ((Center.forget C).obj X')]
    [q : ExactPairing ((Center.forget C).obj X') ((Center.forget C).obj X)]
    (hη : (Center.forget C).map (η_ X X') = η_ ((Center.forget C).obj X) ((Center.forget C).obj X'))
    (hε : (Center.forget C).map (ε_ X' X) = ε_ ((Center.forget C).obj X') ((Center.forget C).obj X))
    {V W : Center C} (h : V ⊗ X ⟶ W ⊗ X) :
    (Center.forget C).map (Pivotal.rightPartialTrace X X' h) =
      Pivotal.rightPartialTrace ((Center.forget C).obj X) ((Center.forget C).obj X') ((Center.forget C).map h) := by
  dsimp only [Pivotal.rightPartialTrace]
  simp only [Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_hom, forget_map_associator_inv, forget_map_rightUnitor_hom,
    forget_map_rightUnitor_inv, hη, hε]
  rfl

/-- The forgetful functor of the Drinfeld centre sends a left partial trace to the left partial
trace in `C`, for pairings of the underlying objects whose coevaluation and evaluation are the
images of those of the centre. -/
theorem forget_map_leftPartialTrace (X X' : Center C) [ExactPairing X X']
    [ExactPairing X' X] [p : ExactPairing ((Center.forget C).obj X) ((Center.forget C).obj X')]
    [q : ExactPairing ((Center.forget C).obj X') ((Center.forget C).obj X)]
    (hη : (Center.forget C).map (η_ X' X) = η_ ((Center.forget C).obj X') ((Center.forget C).obj X))
    (hε : (Center.forget C).map (ε_ X X') = ε_ ((Center.forget C).obj X) ((Center.forget C).obj X'))
    {V W : Center C} (h : X ⊗ V ⟶ X ⊗ W) :
    (Center.forget C).map (Pivotal.leftPartialTrace X X' h) =
      Pivotal.leftPartialTrace ((Center.forget C).obj X) ((Center.forget C).obj X') ((Center.forget C).map h) := by
  dsimp only [Pivotal.leftPartialTrace]
  simp only [Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_hom, forget_map_associator_inv, forget_map_leftUnitor_hom,
    forget_map_leftUnitor_inv, hη, hε]
  rfl

end Trace

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalStructure C]

/-- **The twist of the Drinfeld centre is a kink of the half-braiding.** For the pivotal
structure of the centre of a rigid pivotal category `C`, the underlying morphism of the twist
of the centre at `Y` is the right partial trace in `C` of the half-braiding `Y ⊗ Y ⟶ Y ⊗ Y` of
`Y` at its own underlying object, for the two-sided dual of the underlying object given by the
pivotal structure of `C`. -/
theorem forget_map_pivotalTwist_hom_app (Y : Center C) :
    (Center.forget C).map ((pivotalTwist (Center C) pivotalIso pivotalIso_naturality).hom.app Y) =
      @Pivotal.rightPartialTrace C _ _ ((Center.forget C).obj Y) ((Center.forget C).obj Y)ᘁ _
        (ChosenPivotal.leftDualPairing ((Center.forget C).obj Y)) _ _
        (Y.2.β ((Center.forget C).obj Y)).hom := by
  rw [pivotalTwist_hom_app_eq_rightPartialTrace]
  let _ := ChosenPivotal.leftDualPairing Y
  let _ := ChosenPivotal.leftDualPairing ((Center.forget C).obj Y)
  have hε : (Center.forget C).map (ε_ (Yᘁ : Center C) Y) =
      ε_ (((Center.forget C).obj Y)ᘁ : C) ((Center.forget C).obj Y) := by
    rw [ChosenPivotal.leftDualPairing_evaluation, ChosenPivotal.leftDualPairing_evaluation,
      Functor.map_comp, forget_map_whiskerRight, forget_map_pivotalIso_hom]
    rfl
  exact forget_map_rightPartialTrace Y (Yᘁ : Center C)
    (p := (inferInstance : ExactPairing ((Center.forget C).obj Y) (((Center.forget C).obj Y)ᘁ : C)))
    (q := ChosenPivotal.leftDualPairing ((Center.forget C).obj Y)) rfl hε (β_ Y Y).hom

/-- **The inverse twist of the Drinfeld centre is a negative kink of the half-braiding.** For
the pivotal structure of the centre of a rigid pivotal category `C`, the underlying morphism
of the inverse of the twist of the centre at `Y` is the left partial trace in `C` of the
inverse of the half-braiding of `Y` at its own underlying object, for the two-sided dual of the
underlying object given by the pivotal structure of `C`. -/
theorem forget_map_pivotalTwist_inv_app (Y : Center C) :
    (Center.forget C).map ((pivotalTwist (Center C) pivotalIso pivotalIso_naturality).inv.app Y) =
      @Pivotal.leftPartialTrace C _ _ ((Center.forget C).obj Y) ((Center.forget C).obj Y)ᘁ _
        (ChosenPivotal.leftDualPairing ((Center.forget C).obj Y)) _ _
        (Y.2.β ((Center.forget C).obj Y)).inv := by
  rw [pivotalTwist_inv_app_eq_leftPartialTrace]
  let _ := ChosenPivotal.leftDualPairing Y
  let _ := ChosenPivotal.leftDualPairing ((Center.forget C).obj Y)
  have hη : (Center.forget C).map (η_ (Yᘁ : Center C) Y) =
      η_ (((Center.forget C).obj Y)ᘁ : C) ((Center.forget C).obj Y) := by
    rw [ChosenPivotal.leftDualPairing_coevaluation,
      ChosenPivotal.leftDualPairing_coevaluation, Functor.map_comp, forget_map_whiskerLeft,
      forget_map_pivotalIso_inv]
    rfl
  have h := forget_map_leftPartialTrace Y (Yᘁ : Center C)
    (p := (inferInstance : ExactPairing ((Center.forget C).obj Y) (((Center.forget C).obj Y)ᘁ : C)))
    (q := ChosenPivotal.leftDualPairing ((Center.forget C).obj Y)) hη rfl (β_ Y Y).inv
  rw [forget_map_braiding_inv] at h
  exact h

end Twist

end Center

end CatLib.TensorCategory
