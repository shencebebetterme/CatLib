module

public import CatLib.FusionCategory.Center.DrinfeldIsomorphism

/-! # The tensor identity for the Drinfeld transformation -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CatLib
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

private def braidThreeLeft (P Q R : C) : P ⊗ (Q ⊗ R) ⟶ R ⊗ (Q ⊗ P) :=
  (α_ P Q R).inv ≫ (β_ P Q).hom ▷ R ≫ (α_ Q P R).hom ≫ Q ◁ (β_ P R).hom ≫
    (α_ Q R P).inv ≫ (β_ Q R).hom ▷ P ≫ (α_ R Q P).hom

private def braidThreeRight (P Q R : C) : P ⊗ (Q ⊗ R) ⟶ R ⊗ (Q ⊗ P) :=
  P ◁ (β_ Q R).hom ≫ (α_ P R Q).inv ≫ (β_ P R).hom ▷ Q ≫ (α_ R P Q).hom ≫ R ◁ (β_ P Q).hom

private theorem braidThree_eq (P Q R : C) : braidThreeLeft P Q R = braidThreeRight P Q R :=
  yang_baxter P Q R

set_option maxHeartbeats 1000000 in
/-- Two applications of the braid relation rearrange a double crossing followed by
the crossing of pairs of strands. -/
private theorem braidFourPairs (A B D E : C) :
    (doubleBraiding A B).hom ▷ (D ⊗ E) ≫ (β_ (A ⊗ B) (D ⊗ E)).hom =
      𝟙 _ ⊗≫ (β_ A (B ⊗ D)).hom ▷ E ⊗≫ (β_ B D).hom ▷ (A ⊗ E) ⊗≫
        (D ⊗ B) ◁ (β_ A E).hom ⊗≫ D ◁ (β_ B (E ⊗ A)).hom ⊗≫ 𝟙 _ := by
  calc
    _ = (β_ A B).hom ▷ (D ⊗ E) ⊗≫ (braidThreeLeft B A D) ▷ E ⊗≫
        (D ⊗ A) ◁ (β_ B E).hom ⊗≫ (D ◁ (β_ A E).hom) ▷ B ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_right_hom (A ⊗ B), braiding_tensor_left_hom, braiding_tensor_left_hom]
      dsimp [braidThreeLeft, doubleBraiding]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ D)).hom ▷ E ⊗≫ (β_ B D).hom ▷ (A ⊗ E) ⊗≫
        D ◁ braidThreeLeft B A E ⊗≫ 𝟙 _ := by
      rw [braidThree_eq, braiding_tensor_right_hom A B D]
      dsimp [braidThreeRight, braidThreeLeft]; monoidal
    _ = _ := by
      rw [braidThree_eq, braiding_tensor_right_hom B E A]
      dsimp [braidThreeRight]; monoidal

/-- Moving a cap to the other side of a crossing uses braiding naturality. -/
private theorem braid_to_unit {B : C} (A : C) (f : B ⟶ 𝟙_ C) :
    (β_ A B).hom ≫ f ▷ A ≫ (λ_ A).hom = A ◁ f ≫ (ρ_ A).hom := by
  rw [← braiding_naturality_right_assoc, braiding_tensorUnit_right]
  simp

set_option maxHeartbeats 1000000 in
private theorem braided_tensor_cap {A B D E : C} [ExactPairing A E] [ExactPairing B D] :
    (doubleBraiding A B).hom ▷ (D ⊗ E) ≫ (β_ (A ⊗ B) (D ⊗ E)).hom ≫ ε_ (A ⊗ B) (D ⊗ E) =
      𝟙 _ ⊗≫ (A ◁ ((β_ B D).hom ≫ ε_ B D)) ▷ E ⊗≫ (β_ A E).hom ⊗≫ ε_ A E := by
  rw [← Category.assoc, braidFourPairs, ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ D)).hom ▷ E ⊗≫ (β_ B D).hom ▷ (A ⊗ E) ⊗≫
        (D ⊗ B) ◁ (β_ A E).hom ⊗≫ D ◁ ((β_ B (E ⊗ A)).hom ≫ ε_ A E ▷ B ≫ (λ_ B).hom) ⊗≫ ε_ B D := by
      monoidal
    _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ D)).hom ▷ E ⊗≫ (β_ B D).hom ▷ (A ⊗ E) ⊗≫
        ((D ⊗ B) ◁ ((β_ A E).hom ≫ ε_ A E) ≫ ε_ B D ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [braid_to_unit]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ A (B ⊗ D)).hom ≫ ((β_ B D).hom ≫ ε_ B D) ▷ A ≫ (λ_ A).hom) ▷ E ⊗≫
        (β_ A E).hom ⊗≫ ε_ A E := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [braid_to_unit]; monoidal

variable [RightRigidCategory C]

set_option maxHeartbeats 1000000 in
private theorem drinfeld_pair_caps (X Y : C) :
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
  exact W ◁ e.hom ≫= (drinfeld_pair_caps X Y).symm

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

section Center
variable {B : Type*} [Category* B] [MonoidalCategory B] [RigidCategory B]
attribute [local instance] centerRigid

/-- The canonical balancing on the center associated with a pivot on B. -/
def centerBraidingTwist (p : PivotalStructure B) : BraidingTwist (Center B) :=
  pivotalBraidingTwist (centerPivotal p)

theorem centerBraidingTwist_induced (p : PivotalStructure B) : CenterTwistInducedBy p (centerBraidingTwist p) :=
  centerTwistAut_induced p

end Center
end CatLib.FusionCenter
