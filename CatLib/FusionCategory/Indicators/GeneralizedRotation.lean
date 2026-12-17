/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:20:13 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherCyclicRotation
public import CatLib.FusionCategory.Indicators.SecondIndicatorTrace

/-! # Rotation of tensors with a central source

The generalized indicator of Ng and Schauenburg uses an invariant tensor
whose source is an object in the center. Rotating its first output crosses
the moving dual strand through the source by the specified half-braiding.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

def centralRotateWith (Z : Center C) {X Y D : C}
    (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C) (f : Z.1 ⟶ X ⊗ Y) :
    Z.1 ⟶ Y ⊗ X :=
  𝟙 Z.1 ⊗≫ Z.1 ◁ cup ⊗≫ (Z.2.β D).hom ▷ X ⊗≫ (D ◁ f) ▷ X ⊗≫
    (cap ▷ Y) ▷ X ⊗≫ 𝟙 (Y ⊗ X)

private def centralMate (Z : Center C) {X Y D : C} (cap : D ⊗ X ⟶ 𝟙_ C)
    (f : Z.1 ⟶ X ⊗ Y) : Z.1 ⊗ D ⟶ Y :=
  (Z.2.β D).hom ⊗≫ D ◁ f ⊗≫ cap ▷ Y ⊗≫ 𝟙 Y

private def centralBend (Z : Center C) {D X Y : C} (cup : 𝟙_ C ⟶ D ⊗ X)
    (F : Z.1 ⊗ D ⟶ Y) : Z.1 ⟶ Y ⊗ X :=
  𝟙 Z.1 ⊗≫ Z.1 ◁ cup ⊗≫ F ▷ X ⊗≫ 𝟙 (Y ⊗ X)

private theorem centralRotate_mate (Z : Center C) {X Y D : C} (cup : 𝟙_ C ⟶ D ⊗ X)
    (cap : D ⊗ X ⟶ 𝟙_ C) (f : Z.1 ⟶ X ⊗ Y) :
    centralRotateWith Z cup cap f = centralBend Z cup (centralMate Z cap f) := by
  dsimp only [centralRotateWith,centralBend,centralMate]
  monoidal

private theorem centralMate_transport (Z : Center C) {X Y D E : C} (q : D ⟶ E)
    (cap : E ⊗ X ⟶ 𝟙_ C) (f : Z.1 ⟶ X ⊗ Y) :
    Z.1 ◁ q ≫ centralMate Z cap f = centralMate Z (q ▷ X ≫ cap) f := by
  calc
    _ = ((Z.1 ◁ q) ≫ (Z.2.β E).hom) ⊗≫ E ◁ f ⊗≫ cap ▷ Y ⊗≫ 𝟙 Y := by
      dsimp only [centralMate]; monoidal
    _ = (Z.2.β D).hom ⊗≫ ((q ▷ Z.1) ≫ E ◁ f) ⊗≫ cap ▷ Y ⊗≫ 𝟙 Y := by
      rw [Z.2.naturality]; monoidal
    _ = _ := by rw [←whisker_exchange]; dsimp only [centralMate]; monoidal

private theorem centralBend_transport (Z : Center C) {X Y D E : C} (q : D ⟶ E)
    (cup : 𝟙_ C ⟶ D ⊗ X) (F : Z.1 ⊗ E ⟶ Y) :
    centralBend Z (cup ≫ q ▷ X) F = centralBend Z cup (Z.1 ◁ q ≫ F) := by
  dsimp only [centralBend]; monoidal

private theorem centralRotate_transport (Z : Center C) {X Y D E : C} (q : D ⟶ E)
    (cup : 𝟙_ C ⟶ D ⊗ X) (cap : E ⊗ X ⟶ 𝟙_ C) (f : Z.1 ⟶ X ⊗ Y) :
    centralRotateWith Z (cup ≫ q ▷ X) cap f = centralRotateWith Z cup (q ▷ X ≫ cap) f := by
  rw [centralRotate_mate,centralRotate_mate,centralBend_transport,centralMate_transport]

/-- Rotation by one output, with the central strand passing underneath
the dual of the moving factor. -/
def centralRotate [RightRigidCategory C] (Z : Center C) (p : PivotalStructure C)
    (X Y : C) (f : Z.1 ⟶ X ⊗ Y) : Z.1 ⟶ Y ⊗ X :=
  centralRotateWith Z (rotationCup p X) (ε_ X (Xᘁ)) f

/-- A map on the moving output appears on the last output after rotation. -/
theorem centralRotate_natural_first [RightRigidCategory C] (Z : Center C) (p : PivotalStructure C)
    {X X' Y : C} (g : X ⟶ X') (f : Z.1 ⟶ X ⊗ Y) :
    centralRotate Z p X' Y (f ≫ g ▷ Y) = centralRotate Z p X Y f ≫ Y ◁ g := by
  let D := (Xᘁ : C)
  let E := (X'ᘁ : C)
  let F := centralMate Z (ε_ X D) f
  have mate : centralMate Z (ε_ X' E) (f ≫ g ▷ Y) = Z.1 ◁ gᘁ ≫ F := by
    change _ = Z.1 ◁ gᘁ ≫ centralMate Z (ε_ X D) f
    rw [centralMate_transport]
    calc
      _ = (Z.2.β E).hom ⊗≫ E ◁ f ⊗≫ (E ◁ g ≫ ε_ X' E) ▷ Y ⊗≫ 𝟙 Y := by
        dsimp only [centralMate,E]; monoidal
      _ = _ := by
        rw [show E ◁ g ≫ ε_ X' E = gᘁ ▷ X ≫ ε_ X D from (rightAdjointMate_comp_evaluation g).symm]
        dsimp only [centralMate,E]
  rw [centralRotate,centralRotate,centralRotate_mate,centralRotate_mate,mate,←centralBend_transport,
    rotationCup_dinatural]
  change centralBend Z (rotationCup p X ≫ D ◁ g) F=centralBend Z (rotationCup p X) F ≫ Y ◁ g
  calc
    _ = 𝟙 Z.1 ⊗≫ Z.1 ◁ rotationCup p X ⊗≫ ((Z.1 ⊗ D) ◁ g ≫ F ▷ X') ⊗≫ 𝟙 (Y ⊗ X') := by
      dsimp only [centralBend,D]; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [centralBend,D]; monoidal

/-- Morphisms on the remaining outputs commute with the rotation. -/
theorem centralRotate_natural_rest [RightRigidCategory C] (Z : Center C) (p : PivotalStructure C)
    {X Y Y' : C} (g : Y ⟶ Y') (f : Z.1 ⟶ X ⊗ Y) :
    centralRotate Z p X Y' (f ≫ X ◁ g) = centralRotate Z p X Y f ≫ g ▷ X := by
  let D := (Xᘁ : C)
  have mate : centralMate Z (ε_ X D) (f ≫ X ◁ g) = centralMate Z (ε_ X D) f ≫ g := by
    calc
      _ = (Z.2.β D).hom ⊗≫ D ◁ f ⊗≫ ((D ⊗ X) ◁ g ≫ ε_ X D ▷ Y') ⊗≫ 𝟙 Y' := by
        dsimp only [centralMate,D]; monoidal
      _ = _ := by rw [whisker_exchange]; dsimp only [centralMate,D]; monoidal
  rw [centralRotate,centralRotate,centralRotate_mate,centralRotate_mate,mate]
  dsimp only [centralBend]
  monoidal

/-- Successively moving adjacent blocks past the central source equals
moving their tensor product. The two crossings combine by the
half-braiding axiom. -/
theorem centralRotate_tensor [RightRigidCategory C] (W : Center C) (p : PivotalStructure C)
    (X Y Z : C) (f : W.1 ⟶ X ⊗ (Y ⊗ Z)) :
    centralRotate W p Y (Z ⊗ X) (centralRotate W p X (Y ⊗ Z) f ≫ (α_ Y Z X).hom) ≫
      (α_ Z X Y).hom = centralRotate W p (X ⊗ Y) Z (f ≫ (α_ X Y Z).inv) := by
  let E := (Yᘁ : C)
  let B := (Xᘁ : C)
  let D := E ⊗ B
  let e := rightDualTensorIso X Y
  let q := ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := B) (Y₂ := E)
  let g : E ⟶ D ⊗ X := 𝟙 E ⊗≫ E ◁ rotationCup p X ⊗≫ 𝟙 (D ⊗ X)
  have cap : e.hom ▷ (X ⊗ Y) ≫ q.evaluation' = ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ) :=
    rightDualIso_evaluation (HasRightDual.exact (X := X ⊗ Y)) q
  have cup : rotationCup p (X ⊗ Y) ≫ e.hom ▷ (X ⊗ Y) =
      rotationCup p Y ⊗≫ g ▷ Y ⊗≫ 𝟙 (D ⊗ (X ⊗ Y)) := rotationCup_tensor_nested p X Y
  conv_rhs => rw [centralRotate,←cap,←centralRotate_transport,cup]
  change _ = centralRotateWith W _ (𝟙 _ ⊗≫ E ◁ (ε_ X B ▷ Y) ⊗≫ ε_ Y E) _
  let tail : ((E ⊗ W.1) ⊗ (B ⊗ X)) ⊗ Y ⟶ Z ⊗ (X ⊗ Y) :=
    𝟙 _ ⊗≫ (E ◁ (W.2.β B).hom) ▷ (X ⊗ Y) ⊗≫ (D ◁ f) ▷ (X ⊗ Y) ⊗≫
      (E ◁ (ε_ X B ▷ (Y ⊗ Z))) ▷ (X ⊗ Y) ⊗≫ (ε_ Y E ▷ Z) ▷ (X ⊗ Y) ⊗≫ 𝟙 _
  calc
    _ = 𝟙 W.1 ⊗≫ W.1 ◁ rotationCup p Y ⊗≫
        ((W.2.β E).hom ▷ (𝟙_ C) ≫ (E ⊗ W.1) ◁ rotationCup p X) ▷ Y ⊗≫ tail := by
      dsimp only [centralRotate,centralRotateWith,tail,D,E,B]; monoidal
    _ = _ := by
      rw [←whisker_exchange]
      dsimp only [centralRotateWith,g,tail,D,E,B]
      rw [W.2.monoidal]
      monoidal

/-- On a map to a single output, rotation acts by the inverse twist of
the central source (Ng–Schauenburg, Lemma 2.7). -/
theorem centralRotate_to_unit [RigidCategory C] (Z : Center C) (p : PivotalStructure C)
    (t : BraidingTwist (Center C)) (ht : FusionCenter.CenterTwistInducedBy p t)
    {X : C} (f : Z.1 ⟶ X) :
    centralRotate Z p X (𝟙_ C) (f ≫ (ρ_ X).inv) =
      (t.θ.inv.app Z).f ≫ f ≫ (λ_ X).inv := by
  let D := (Xᘁ : C)
  let DD := (Dᘁ : C)
  let v : DD ⟶ X := p.iso.inv.app X
  let a : Z.1 ⟶ X := (t.θ.inv.app Z).f ≫ f
  let b := (Z.2.β D).hom ≫ D ◁ f ≫ ε_ X D
  have cap : b=(a ≫ p.iso.hom.app X) ▷ D ≫ ε_ D DD := by
    rw [show b=a ▷ D ≫ pivotalCap p X from (inverseTwist_cap p t ht Z f).symm]
    simp only [pivotalCap,comp_whiskerRight,Category.assoc]
    rfl
  have adj : tensorRightHomEquiv Z.1 D DD (𝟙_ C) ((a ≫ p.iso.hom.app X) ▷ D ≫ ε_ D DD) =
      (a ≫ p.iso.hom.app X) ≫ (λ_ DD).inv :=
    tensorRightHomEquiv_whiskerRight_comp_evaluation (a ≫ p.iso.hom.app X)
  calc
    _ = 𝟙 Z.1 ⊗≫ Z.1 ◁ rotationCup p X ⊗≫ b ▷ X ⊗≫ 𝟙 ((𝟙_ C) ⊗ X) := by
      dsimp only [centralRotate,centralRotateWith,b,D]
      monoidal
    _ = 𝟙 Z.1 ⊗≫ Z.1 ◁ η_ D DD ⊗≫ ((Z.1 ⊗ D) ◁ v ≫ b ▷ X) ⊗≫
        𝟙 ((𝟙_ C) ⊗ X) := by dsimp only [rotationCup,v,D,DD]; monoidal
    _ = (tensorRightHomEquiv Z.1 D DD (𝟙_ C) b) ≫ (𝟙_ C) ◁ p.iso.inv.app X := by
      rw [whisker_exchange]
      dsimp only [tensorRightHomEquiv,Equiv.coe_fn_mk]
      monoidal
    _ = _ := by
      rw [cap,adj]
      simp [a]

end CatLib
