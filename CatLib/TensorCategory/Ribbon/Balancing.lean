/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 01:35:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.BraidedTensorPairing

/-! # The tensor law of the Drinfeld comparison

A twist and a pivotal structure determine one another by composition with
the natural isomorphism to the double dual. Both constructions use the same
tensor identity for that isomorphism.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

namespace FusionCenter

set_option maxHeartbeats 1000000 in
private theorem braided_tensor_cap {A B D E : C} [ExactPairing A E] [ExactPairing B D] :
    (doubleBraiding A B).hom ▷ (D ⊗ E) ≫ (β_ (A ⊗ B) (D ⊗ E)).hom ≫ ε_ (A ⊗ B) (D ⊗ E) =
      𝟙 _ ⊗≫ (A ◁ ((β_ B D).hom ≫ ε_ B D)) ▷ E ⊗≫ (β_ A E).hom ⊗≫ ε_ A E :=
  braided_tensorPairing (ε_ A E) (ε_ B D)

variable [RightRigidCategory C]

set_option maxHeartbeats 1000000 in
/-- The tensor identity evaluated against the tensor product pairing. -/
theorem drinfeldIso_tensor_evaluation (X Y : C) :
    ((drinfeldIso X).hom ⊗ₘ (drinfeldIso Y).hom) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
       ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) ((((Xᘁ : C)ᘁ : C)) ⊗ (((Yᘁ : C)ᘁ : C))) =
    (doubleBraiding X Y).hom ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ (β_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))).hom ≫
      ε_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := by
  rw [braided_tensor_cap, ExactPairing.tensor_evaluation, tensorHom_def']
  let D := (Yᘁ : C)
  let E := (Xᘁ : C)
  let evY := ε_ D (Dᘁ : C)
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ ((drinfeldIso Y).hom ▷ D)) ▷ E ⊗≫
        ((drinfeldIso X).hom ▷ ((Dᘁ : C) ⊗ D) ≫ (Eᘁ : C) ◁ evY) ▷ E ⊗≫ ε_ E (Eᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ ((drinfeldIso Y).hom ▷ D ≫ evY)) ▷ E ⊗≫
        ((drinfeldIso X).hom ▷ E ≫ ε_ E (Eᘁ : C)) := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [show (drinfeldIso Y).hom ▷ D ≫ evY = _ from drinfeldIso_evaluation Y,
      show (drinfeldIso X).hom ▷ E ≫ ε_ E (Eᘁ : C) = _ from drinfeldIso_evaluation X]; monoidal

/-- The Drinfeld map on a tensor product differs from the tensor of the two Drinfeld
maps by the inverse double braiding (EGNO 8.9.3). -/
theorem drinfeldIso_tensor (X Y : C) :
    (doubleBraiding X Y).hom ≫ (drinfeldIso (X ⊗ Y)).hom =
      ((drinfeldIso X).hom ⊗ₘ (drinfeldIso Y).hom) ≫ (doubleDualTensor X Y).hom := by
  let W := X ⊗ Y
  let D := (Yᘁ : C) ⊗ (Xᘁ : C)
  let e := rightDualTensorIso X Y
  let a := rightDualTensorIso (Yᘁ : C) (Xᘁ : C)
  let d := (doubleBraiding X Y).hom
  let u := (drinfeldIso X).hom ⊗ₘ (drinfeldIso Y).hom
  have capE : e.hom ▷ W ≫ ε_ (X ⊗ Y) D = ε_ W (Wᘁ : C) :=
    rightDualIso_evaluation (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := Xᘁ) (X₂ := Y) (Y₂ := Yᘁ))
  have capA : a.inv ▷ D ≫ ε_ D (Dᘁ : C) = ε_ D (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) :=
    rightDualIso_evaluation
      (ExactPairing.tensor (X₁ := (Yᘁ : C)) (Y₁ := ((Yᘁ : C)ᘁ : C))
        (X₂ := (Xᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C))) (HasRightDual.exact (X := D))
  change d ≫ (drinfeldIso W).hom = u ≫ a.inv ≫ e.homᘁ
  apply (cancel_mono (λ_ ((Wᘁ : C)ᘁ : C)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation (d ≫ (drinfeldIso W).hom),
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation (u ≫ a.inv ≫ e.homᘁ)]
  apply congrArg
  change (d ≫ (drinfeldIso W).hom) ▷ (Wᘁ : C) ≫ ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) =
    (u ≫ a.inv ≫ e.homᘁ) ▷ (Wᘁ : C) ≫ _
  simp only [comp_whiskerRight, Category.assoc]
  rw [drinfeldIso_evaluation W, rightAdjointMate_comp_evaluation e.hom]
  rw [← capE, ← braiding_naturality_right_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc a.inv, ← whisker_exchange_assoc u, capA]
  exact W ◁ e.hom ≫= (drinfeldIso_tensor_evaluation X Y).symm

/-- A pivotal structure on a braided rigid category gives its canonical balancing. -/
def pivotalBraidingTwist (p : PivotalStructure C) : BraidingTwist C where
  θ := p.iso ≪≫ (drinfeldNatIso C).symm
  tensor X Y := by
    let d := (doubleBraiding X Y).hom
    let a (X : C) : X ⟶ X := p.iso.hom.app X ≫ (drinfeldIso X).inv
    change p.iso.hom.app (X ⊗ Y) ≫ (drinfeldIso (X ⊗ Y)).inv = d ≫ (a X ⊗ₘ a Y)
    apply (cancel_mono (drinfeldIso (X ⊗ Y)).hom).mp
    have hc : d ≫ (a X ⊗ₘ a Y) = (a X ⊗ₘ a Y) ≫ d := by
      simp [d, doubleBraiding, braiding_naturality]
    rw [Category.assoc (p.iso.hom.app _), Iso.inv_hom_id, Category.comp_id, hc, Category.assoc, drinfeldIso_tensor,
      ← Category.assoc (a X ⊗ₘ a Y), tensorHom_comp_tensorHom]
    simpa [a] using p.tensor X Y

end FusionCenter
open FusionCenter
variable [RightRigidCategory C]

/-- Composing the twist with Drinfeld's comparison gives the associated pivot. -/
def BraidingTwist.toPivotal (t : BraidingTwist C) : PivotalStructure C where
  iso := t.θ ≪≫ drinfeldNatIso C
  tensor X Y := by
    let a (Z : C) : Z ⟶ Z := t.θ.hom.app Z
    have hc : (doubleBraiding X Y).hom ≫ (a X ⊗ₘ a Y) =
        (a X ⊗ₘ a Y) ≫ (doubleBraiding X Y).hom := by
      simp [doubleBraiding, braiding_naturality]
    change t.θ.hom.app (X ⊗ Y) ≫ (drinfeldIso (X ⊗ Y)).hom =
      ((a X ≫ (drinfeldIso X).hom) ⊗ₘ (a Y ≫ (drinfeldIso Y).hom)) ≫ _
    rw [t.tensor, hc, Category.assoc, drinfeldIso_tensor, ← Category.assoc, tensorHom_comp_tensorHom]

namespace FusionCenter

/-- The twist corresponding to the pivot of a balancing is the original twist. -/
theorem pivotalBraidingTwist_toPivotal {A : Type*} [Category* A] [MonoidalCategory A]
    [BraidedCategory A] [RightRigidCategory A] (t : BraidingTwist A) :
    pivotalBraidingTwist t.toPivotal = t := by
  have ext (s t : BraidingTwist A) (h : s.θ = t.θ) : s = t := by
    cases s
    cases t
    cases h
    rfl
  apply ext
  change (t.θ ≪≫ drinfeldNatIso A) ≪≫ (drinfeldNatIso A).symm = _
  simp

/-- The pivot recovered from its balancing is the given pivot. -/
theorem toPivotal_pivotalBraidingTwist (p : PivotalStructure C) :
    (pivotalBraidingTwist p).toPivotal = p := by
  have ext (p q : PivotalStructure C) (h : p.iso = q.iso) : p = q := by
    cases p
    cases q
    cases h
    rfl
  apply ext
  change (p.iso ≪≫ (drinfeldNatIso C).symm) ≪≫ drinfeldNatIso C = _
  simp

end FusionCenter

/-- Balancings correspond to pivotal structures by composition with the Drinfeld map. -/
def braidingTwistEquivPivotal (C : Type*) [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] : BraidingTwist C ≃ PivotalStructure C where
  toFun := BraidingTwist.toPivotal
  invFun := pivotalBraidingTwist
  left_inv := pivotalBraidingTwist_toPivotal
  right_inv := toPivotal_pivotalBraidingTwist

end CatLib
