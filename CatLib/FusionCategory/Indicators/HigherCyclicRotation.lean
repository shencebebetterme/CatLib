/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Trace

public import CatLib.TensorCategory.Pivotal.PivotalTensor
public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-! # Cyclic rotation of an invariant tensor

Rotate the first factor of a form on the tensor unit to the last position.
The right dual and the pivot supply the two bends of the moving strand.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Bend the first factor from the left to the right using a specified cup
and cap. The two maps have the same tensor order. -/
def rotateFormWith {X Y D : C} (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ X ⊗ Y) : 𝟙_ C ⟶ Y ⊗ X :=
  cup ⊗≫ (D ◁ f) ▷ X ⊗≫ (cap ▷ Y) ▷ X ⊗≫ 𝟙 (Y ⊗ X)

private theorem rotateForm_transport {X Y D E : C} (q : D ⟶ E) (cup : 𝟙_ C ⟶ D ⊗ X)
    (cap : E ⊗ X ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateFormWith (cup ≫ q ▷ X) cap f = rotateFormWith cup (q ▷ X ≫ cap) f := by
  calc
    _ = cup ⊗≫ (q ▷ (𝟙_ C) ≫ E ◁ f) ▷ X ⊗≫ (cap ▷ Y) ▷ X ⊗≫ 𝟙 (Y ⊗ X) := by
      dsimp only [rotateFormWith]
      monoidal
    _ = _ := by rw [← whisker_exchange]; dsimp only [rotateFormWith]; monoidal

variable [RightRigidCategory C]

/-- The first-factor rotation of an invariant tensor. -/
def rotateForm (p : PivotalStructure C) (X Y : C) (f : 𝟙_ C ⟶ X ⊗ Y) : 𝟙_ C ⟶ Y ⊗ X :=
  rotateFormWith (rotationCup p X) (ε_ X (Xᘁ)) f

private theorem rotationCup_tensor (p : PivotalStructure C) (X Y : C) :
    let D := (Yᘁ : C) ⊗ (Xᘁ : C)
    let a := ExactPairing.tensor (X₁ := (Yᘁ : C)) (X₂ := (Xᘁ : C))
      (Y₁ := ((Yᘁ : C)ᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C))
    rotationCup p (X ⊗ Y) ≫ (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) =
      a.coevaluation' ≫ D ◁ (p.iso.inv.app X ⊗ₘ p.iso.inv.app Y) := by
  intro D a
  let e := rightDualTensorIso X Y
  let h := rightDualTensorIso (Yᘁ : C) (Xᘁ : C)
  have cu := rightDualIso_coevaluation (HasRightDual.exact (X := D)) a
  change η_ D (Dᘁ) ≫ D ◁ h.hom = _ at cu
  have piv : p.iso.app (X ⊗ Y) = ((p.iso.app X) ⊗ᵢ (p.iso.app Y)) ≪≫ doubleDualTensor X Y :=
    Iso.ext (p.tensor X Y)
  change (η_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) ≫
    ((X ⊗ Y)ᘁ : C) ◁ (p.iso.app (X ⊗ Y)).inv) ≫ e.hom ▷ (X ⊗ Y) = _
  rw [piv]
  let x : ((Xᘁ : C)ᘁ : C) ⟶ X := p.iso.inv.app X
  let y : ((Yᘁ : C)ᘁ : C) ⟶ Y := p.iso.inv.app Y
  change (η_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) ≫
    ((X ⊗ Y)ᘁ : C) ◁ ((rightAdjointMate e.inv ≫ h.hom) ≫ (x ⊗ₘ y))) ≫ e.hom ▷ (X ⊗ Y) = _
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc (η_ _ _) (_ ◁ rightAdjointMate e.inv), coevaluation_comp_rightAdjointMate, Category.assoc,
    ← whisker_exchange_assoc e.inv h.hom, ← whisker_exchange_assoc e.inv, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, Category.comp_id, ← Category.assoc, cu]

/-- Under the canonical dual of a tensor product, its pivotal cup is
the nested pair of pivotal cups in reverse dual order. -/
theorem rotationCup_tensor_nested (p : PivotalStructure C) (X Y : C) :
    let E := (Yᘁ : C)
    let D := E ⊗ (Xᘁ : C)
    let g : E ⟶ D ⊗ X := 𝟙 E ⊗≫ E ◁ rotationCup p X ⊗≫ 𝟙 (D ⊗ X)
    rotationCup p (X ⊗ Y) ≫ (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) =
      rotationCup p Y ⊗≫ g ▷ Y ⊗≫ 𝟙 (D ⊗ (X ⊗ Y)) := by
  intro E D g
  let B := (Xᘁ : C)
  let N := (Eᘁ : C)
  let M := (Bᘁ : C)
  let x : M ⟶ X := p.iso.inv.app X
  let y : N ⟶ Y := p.iso.inv.app Y
  refine (rotationCup_tensor p X Y).trans ?_
  change (η_ E N ⊗≫ (E ◁ η_ B M) ▷ N ⊗≫ 𝟙 (D ⊗ (M ⊗ N))) ≫
    D ◁ (x ⊗ₘ y) = _
  calc
    _ = η_ E N ⊗≫ (g ▷ N ≫ (D ⊗ X) ◁ y) ⊗≫ 𝟙 (D ⊗ (X ⊗ Y)) := by
      rw [MonoidalCategory.tensorHom_def]
      dsimp only [g, rotationCup, E, B, N, M, D, x, y]
      monoidal
    _ = _ := by rw [← whisker_exchange]; dsimp only [rotationCup, E, N, y]; monoidal

/-- Two successive rotations around adjacent factors equal rotation of
their tensor product. -/
theorem rotateForm_tensor (p : PivotalStructure C) (X Y Z : C) (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    rotateForm p Y (Z ⊗ X) (rotateForm p X (Y ⊗ Z) f ≫ (α_ Y Z X).hom) ≫ (α_ Z X Y).hom =
      rotateForm p (X ⊗ Y) Z (f ≫ (α_ X Y Z).inv) := by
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
  conv_rhs => rw [rotateForm, ← cap, ← rotateForm_transport, cup]
  change _ = rotateFormWith _ (𝟙 _ ⊗≫ E ◁ (ε_ X B ▷ Y) ⊗≫ ε_ Y E) _
  dsimp only [rotateForm, rotateFormWith, g, E, B, D]
  monoidal

private def mateForm {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) : (Xᘁ : C) ⟶ Y :=
  𝟙 (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ f ⊗≫ ε_ X (Xᘁ : C) ▷ Y ⊗≫ 𝟙 Y

private theorem rotateForm_mate (p : PivotalStructure C) {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p X Y f = rotationCup p X ≫ mateForm f ▷ X := by
  dsimp only [rotateForm, rotateFormWith, mateForm]
  monoidal

/-- A map in the first factor passes to the last factor after rotation. -/
theorem rotateForm_natural_first (p : PivotalStructure C) {X X' Y : C}
    (g : X ⟶ X') (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p X' Y (f ≫ g ▷ Y) = rotateForm p X Y f ≫ Y ◁ g := by
  have mate : mateForm (f ≫ g ▷ Y) = gᘁ ≫ mateForm f := by
    calc
      _ = 𝟙 (X'ᘁ : C) ⊗≫ (X'ᘁ : C) ◁ f ⊗≫ (((X'ᘁ : C) ◁ g ≫ ε_ X' (X'ᘁ : C)) ▷ Y) ⊗≫ 𝟙 Y := by
        dsimp only [mateForm]; monoidal
      _ = 𝟙 (X'ᘁ : C) ⊗≫ ((X'ᘁ : C) ◁ f ≫ gᘁ ▷ (X ⊗ Y)) ⊗≫ ε_ X (Xᘁ : C) ▷ Y ⊗≫ 𝟙 Y := by
        rw [← rightAdjointMate_comp_evaluation]; monoidal
      _ = _ := by rw [whisker_exchange]; dsimp only [mateForm]; monoidal
  rw [rotateForm_mate, rotateForm_mate, mate, comp_whiskerRight, ← Category.assoc,
    rotationCup_dinatural, Category.assoc, whisker_exchange, Category.assoc]

/-- A map in the remaining factors passes through a pivotal rotation. -/
theorem rotateForm_natural_rest (p : PivotalStructure C) {X Y Y' : C}
    (g : Y ⟶ Y') (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p X Y' (f ≫ X ◁ g) = rotateForm p X Y f ≫ g ▷ X := by
  have mate : mateForm (f ≫ X ◁ g) = mateForm f ≫ g := by
    calc
      _ = 𝟙 (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ f ⊗≫ (((Xᘁ : C) ⊗ X) ◁ g ≫ ε_ X (Xᘁ : C) ▷ Y') ⊗≫ 𝟙 Y' := by
        dsimp only [mateForm]; monoidal
      _ = _ := by rw [whisker_exchange]; dsimp only [mateForm]; monoidal
  rw [rotateForm_mate, rotateForm_mate, mate, comp_whiskerRight, Category.assoc]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- A full rotation of a single invariant vector is the identity under the
unit comparison of the pivot. -/
theorem rotateForm_to_unit (p : PivotalStructure C)
    (hp : p.iso.app (𝟙_ C) = FusionCenter.doubleDualUnit) {X : C} (f : 𝟙_ C ⟶ X) :
    rotateForm p X (𝟙_ C) (f ≫ (ρ_ X).inv) = f ≫ (λ_ X).inv := by
  let U := 𝟙_ C
  let D := (Uᘁ : C)
  let e := FusionCenter.unitRightDual (C := C)
  have cup : rotationCup p U ≫ e.hom ▷ U = (ρ_ U).inv := by
    have canonical : η_ U D ≫ U ◁ e.hom = (ρ_ U).inv :=
      rightDualIso_coevaluation (RightRigidCategory.rightDual U).exact exactPairingUnit
    change (η_ D (Dᘁ : C) ≫ D ◁ (p.iso.app (𝟙_ C)).inv) ≫ e.hom ▷ U = _
    rw [hp]
    change (η_ D (Dᘁ : C) ≫ D ◁ (rightAdjointMate e.inv ≫ e.hom)) ≫ e.hom ▷ U = _
    rw [whiskerLeft_comp, Category.assoc, Category.assoc, whisker_exchange,
      ← Category.assoc (η_ _ _), coevaluation_comp_rightAdjointMate,
      Category.assoc, ← Category.assoc (e.inv ▷ _), ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp, canonical]
  have cap : e.hom ▷ U ≫ (ρ_ U).hom = ε_ U D :=
    rightDualIso_evaluation (RightRigidCategory.rightDual U).exact exactPairingUnit
  have unit : rotateForm p U U (ρ_ U).inv = (λ_ U).inv := by
    rw [rotateForm, ← cap, ← rotateForm_transport, cup]
    dsimp only [rotateFormWith, U]
    monoidal
  calc
    _ = rotateForm p X U ((ρ_ U).inv ≫ f ▷ U) := by congr 1; monoidal
    _ = rotateForm p U U (ρ_ U).inv ≫ U ◁ f := rotateForm_natural_first p f _
    _ = _ := by rw [unit]; monoidal

end CatLib
