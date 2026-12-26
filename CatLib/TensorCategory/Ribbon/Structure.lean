/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 01:35:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
public import CatLib.TensorCategory.Braided.Twist
public import CatLib.TensorCategory.Pivotal.Structure
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! # Drinfeld comparison, ribbon structures and traces

Only the chosen right duals enter the comparison and the ribbon condition.
The trace also makes sense for an arbitrary automorphism of the identity.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The Drinfeld isomorphism for `X` compares two right duals of `Xᘁ`: the
braided pairing with `X`, and the chosen pairing with `Xᘁᘁ`. Its forward map
uses the book's crossing `c(X,X*)` before evaluation as in (8.30). -/
def drinfeldIso (X : C) [HasRightDual X] [HasRightDual (Xᘁ : C)] : X ≅ ((Xᘁ : C)ᘁ : C) :=
  rightDualIso (BraidedCategory.exactPairing_swap X (Xᘁ : C)) (inferInstance : ExactPairing (Xᘁ : C) ((Xᘁ : C)ᘁ : C))

/-- Expanding the dual comparison inserts the coevaluation of `Xᘁ`, crosses
`X` and its dual, then contracts them, leaving `Xᘁᘁ` (8.30). -/
theorem drinfeldIso_hom (X : C) [HasRightDual X] [HasRightDual (Xᘁ : C)] :
    (drinfeldIso X).hom = (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫
      (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom := by
  change (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ X ◁ (𝟙 (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C)) ≫ (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫
      ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom = _
  simp

/-- A ribbon structure is a chosen balancing automorphism compatible with taking
right duals in the given braided category. -/
structure RibbonStructure (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] extends BraidingTwist C where
  /-- Taking the dual of each twist gives the twist on the dual object. -/
  ribbon : toBraidingTwist.IsRibbon

variable [RightRigidCategory C]

/-- Bundle a ribbon automorphism without changing any of its components. -/
def RibbonStructure.ofTwist (θ : 𝟭 C ≅ 𝟭 C) (h : TensorCategory.IsRibbon θ) : RibbonStructure C :=
  ⟨⟨θ, h.1⟩, h.2⟩

theorem RibbonStructure.isRibbonTwist (r : RibbonStructure C) : TensorCategory.IsRibbon r.θ :=
  ⟨r.tensor, r.ribbon⟩

/-- Close an endomorphism with an automorphism of the identity and the Drinfeld map. -/
def TensorCategory.ribbonTrace (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  (leftQuantumTrace (f ≫ θ.hom.app X ≫ (drinfeldIso X).hom)).asHom

/-- Given the ribbon structure `r`, close the endomorphism `f` using the
pivotal map obtained by composing the twist and the Drinfeld isomorphism. -/
def RibbonStructure.trace (r : RibbonStructure C) {X : C} (f : X ⟶ X) : End (𝟙_ C) :=
  End.of (TensorCategory.ribbonTrace r.θ f)

namespace FusionCenter

section Braided
variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B]

theorem drinfeldIso_evaluation (X : B) :
    (drinfeldIso X).hom ▷ (Xᘁ : B) ≫ ε_ (Xᘁ : B) ((Xᘁ : B)ᘁ) =
      (β_ X (Xᘁ : B)).hom ≫ ε_ X (Xᘁ : B) :=
  rightDualIso_evaluation (BraidedCategory.exactPairing_swap X (Xᘁ : B)) _

/-- The Drinfeld isomorphism is natural, by sliding the map and its mate around
the crossing and across the evaluation. -/
theorem drinfeldIso_natural {X Y : B} (f : X ⟶ Y) :
    f ≫ (drinfeldIso Y).hom = (drinfeldIso X).hom ≫ (doubleDual B).map f := by
  apply (cancel_mono (λ_ _).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation (f ≫ _),
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation ((drinfeldIso X).hom ≫ _)]
  apply congrArg
  change (f ≫ (drinfeldIso Y).hom) ▷ (Yᘁ : B) ≫ _ =
    ((drinfeldIso X).hom ≫ (fᘁ)ᘁ) ▷ (Yᘁ : B) ≫ _
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, drinfeldIso_evaluation,
    braiding_naturality_left_assoc, ← rightAdjointMate_comp_evaluation, ← braiding_naturality_right_assoc,
    rightAdjointMate_comp_evaluation (fᘁ), ← whisker_exchange_assoc, drinfeldIso_evaluation]

def drinfeldNatIso (B : Type*) [Category* B] [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B] :
    𝟭 B ≅ doubleDual B := NatIso.ofComponents (fun X => drinfeldIso X) (fun f => drinfeldIso_natural f)

end Braided

end FusionCenter
end CatLib
