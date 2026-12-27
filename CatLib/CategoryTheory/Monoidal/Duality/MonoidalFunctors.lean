/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65.
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MateNaturality
public import CatLib.CategoryTheory.RightDualMonoidal

/-! # Monoidal structures on the two dual functors

Both functors reverse arrows and the order of the factors. The left tensorator
is characterized by the mate of the identity. For right duals we use the
already established laws for the inverse tensorator of `rightDualOpFunctor`.

The structures are explicit so they may be used as local instances without
changing any existing choice of tensorator.
-/

@[expose] public section
noncomputable section

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Left

open ExactPairing

variable [LeftRigidCategory C]

/-- The isomorphism `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` is the mate of the identity of `X ⊗ Y`. -/
theorem areMates_leftDualTensorIso_hom (X Y : C) :
    AreMates (leftDualTensorIso X Y).hom (𝟙 (X ⊗ Y)) :=
  areMates_leftDualIso_hom _ _

/-- The isomorphism `ᘁY ⊗ ᘁX ≅ ᘁ(X ⊗ Y)` is the mate of the identity of `X ⊗ Y`. -/
theorem areMates_leftDualTensorIso_inv (X Y : C) :
    AreMates (leftDualTensorIso X Y).inv (𝟙 (X ⊗ Y)) :=
  areMates_leftDualIso_inv _ _

variable (C) in
/-- The isomorphism between the chosen left dual of the unit object and the unit object. -/
def leftDualUnitIso :
    @HasLeftDual.leftDual C _ _ (𝟙_ C) (LeftRigidCategory.leftDual _) ≅ 𝟙_ C :=
  leftDualIso (@HasLeftDual.exact C _ _ _ (LeftRigidCategory.leftDual _)) exactPairingUnit

/-- The isomorphism `ᘁ𝟙 ≅ 𝟙` is the mate of the identity of the unit object. -/
theorem areMates_leftDualUnitIso_hom :
    @AreMates C _ _ _ _ _ _ (@HasLeftDual.exact C _ _ _ (LeftRigidCategory.leftDual _))
      exactPairingUnit (leftDualUnitIso C).hom (𝟙 (𝟙_ C)) :=
  areMates_leftDualIso_hom _ _

/-- The isomorphism `𝟙 ≅ ᘁ𝟙` is the mate of the identity of the unit object. -/
theorem areMates_leftDualUnitIso_inv :
    @AreMates C _ _ _ _ _ _ exactPairingUnit
      (@HasLeftDual.exact C _ _ _ (LeftRigidCategory.leftDual _)) (leftDualUnitIso C).inv
      (𝟙 (𝟙_ C)) :=
  areMates_leftDualIso_inv _ _

/-- The isomorphism `ᘁ(X ⊗ Z) ≅ ᘁZ ⊗ ᘁX` is natural in `X`. -/
theorem leftDualTensorIso_hom_natural_left {X Y : C} (f : X ⟶ Y) (Z : C) :
    (leftDualTensorIso Y Z).hom ≫ (ᘁZ : C) ◁ (ᘁf) = (ᘁ(f ▷ Z)) ≫ (leftDualTensorIso X Z).hom :=
  ((areMates_leftDualTensorIso_hom Y Z).comp (areMates_leftAdjointMate f).whiskerLeft).ext
    ((areMates_leftAdjointMate (f ▷ Z)).comp (areMates_leftDualTensorIso_hom X Z))
    (by rw [Category.comp_id, Category.id_comp])

/-- The isomorphism `ᘁ(Z ⊗ X) ≅ ᘁX ⊗ ᘁZ` is natural in `X`. -/
theorem leftDualTensorIso_hom_natural_right (Z : C) {X Y : C} (f : X ⟶ Y) :
    (leftDualTensorIso Z Y).hom ≫ (ᘁf) ▷ (ᘁZ : C) = (ᘁ(Z ◁ f)) ≫ (leftDualTensorIso Z X).hom :=
  ((areMates_leftDualTensorIso_hom Z Y).comp (areMates_leftAdjointMate f).whiskerRight).ext
    ((areMates_leftAdjointMate (Z ◁ f)).comp (areMates_leftDualTensorIso_hom Z X))
    (by rw [Category.comp_id, Category.id_comp])

/-- The isomorphisms `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` are compatible with the associators. -/
theorem leftDualTensorIso_hom_associativity (X Y Z : C) :
    (ᘁ(α_ X Y Z).hom) ≫ (leftDualTensorIso (X ⊗ Y) Z).hom ≫
        (ᘁZ : C) ◁ (leftDualTensorIso X Y).hom =
      (leftDualTensorIso X (Y ⊗ Z)).hom ≫ (leftDualTensorIso Y Z).hom ▷ (ᘁX : C) ≫
        (α_ (ᘁZ : C) (ᘁY) (ᘁX)).hom :=
  ((areMates_leftAdjointMate (α_ X Y Z).hom).comp
      ((areMates_leftDualTensorIso_hom (X ⊗ Y) Z).comp
        (areMates_leftDualTensorIso_hom X Y).whiskerLeft)).ext
    ((areMates_leftDualTensorIso_hom X (Y ⊗ Z)).comp
      ((areMates_leftDualTensorIso_hom Y Z).whiskerRight.comp areMates_associator))
    (by simp only [id_whiskerRight, Category.comp_id, Category.id_comp,
      MonoidalCategory.whiskerLeft_id])

/-- The isomorphisms `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` and `ᘁ𝟙 ≅ 𝟙` are compatible with the left
unitor. -/
theorem leftDualTensorIso_hom_left_unitality (X : C) :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    (ρ_ (ᘁX : C)).inv = (ᘁ(λ_ X).hom) ≫ (leftDualTensorIso (𝟙_ C) X).hom ≫
      (ᘁX : C) ◁ (leftDualUnitIso C).hom :=
  letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  (AreMates.inv (f := ρ_ (ᘁX : C)) (g := (λ_ X).symm) areMates_rightUnitor).ext
    ((areMates_leftAdjointMate (λ_ X).hom).comp
      ((areMates_leftDualTensorIso_hom (𝟙_ C) X).comp areMates_leftDualUnitIso_hom.whiskerLeft))
    (by simp only [Iso.symm_inv, id_whiskerRight, Category.comp_id, Category.id_comp])

/-- The isomorphisms `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` and `ᘁ𝟙 ≅ 𝟙` are compatible with the right
unitor. -/
theorem leftDualTensorIso_hom_right_unitality (X : C) :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    (λ_ (ᘁX : C)).inv = (ᘁ(ρ_ X).hom) ≫ (leftDualTensorIso X (𝟙_ C)).hom ≫
      (leftDualUnitIso C).hom ▷ (ᘁX : C) :=
  letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  (AreMates.inv (f := λ_ (ᘁX : C)) (g := (ρ_ X).symm) areMates_leftUnitor).ext
    ((areMates_leftAdjointMate (ρ_ X).hom).comp
      ((areMates_leftDualTensorIso_hom X (𝟙_ C)).comp
        areMates_leftDualUnitIso_hom.whiskerRight))
    (by simp only [Iso.symm_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      Category.id_comp])

variable (C) in
/-- The left dual functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ` of a left rigid monoidal category is monoidal: its
tensorator is `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` and its unit is `ᘁ𝟙 ≅ 𝟙`. -/
@[instance_reducible]
def leftDualMonoidal : (leftDualFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (leftDualUnitIso C).op.mop
      μIso X Y := (leftDualTensorIso X Y).op.mop
      μIso_hom_natural_left f Z := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        (leftDualTensorIso_hom_natural_left f Z))
      μIso_hom_natural_right Z f := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        (leftDualTensorIso_hom_natural_right Z f))
      associativity X Y Z := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        ((Category.assoc _ _ _).trans
          ((leftDualTensorIso_hom_associativity X Y Z).trans (Category.assoc _ _ _).symm)))
      left_unitality X := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        ((leftDualTensorIso_hom_left_unitality X).trans (Category.assoc _ _ _).symm))
      right_unitality X := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        ((leftDualTensorIso_hom_right_unitality X).trans (Category.assoc _ _ _).symm)) }

attribute [local instance] leftDualMonoidal

@[simp] theorem leftDualFunctor_μ (X Y : C) :
    Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop := rfl

@[simp] theorem leftDualFunctor_ε :
    Functor.LaxMonoidal.ε (leftDualFunctor C) = (leftDualUnitIso C).hom.op.mop := rfl

end Left

section Right

variable [RightRigidCategory C]

/-- The isomorphism `𝟙ᘁ ≅ 𝟙` is the inverse of the comparison of the unit object with its
chosen right dual. -/
theorem rightDualUnitIso_inv : (rightDualUnitIso C).inv = (unitIsoRightDual (C := C)).hom :=
  rfl

/-- The isomorphism `(X ⊗ Z)ᘁ ≅ Zᘁ ⊗ Xᘁ` is natural in `X`. -/
theorem rightDualTensorIso_hom_natural_left {X Y : C} (f : X ⟶ Y) (Z : C) :
    (rightDualTensorIso Y Z).hom ≫ (Zᘁ : C) ◁ fᘁ = (f ▷ Z)ᘁ ≫ (rightDualTensorIso X Z).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc,
    whiskerLeft_rightAdjointMate_comp_rightDualTensorIso_inv, Iso.hom_inv_id_assoc]

/-- The isomorphism `(Z ⊗ X)ᘁ ≅ Xᘁ ⊗ Zᘁ` is natural in `X`. -/
theorem rightDualTensorIso_hom_natural_right (Z : C) {X Y : C} (f : X ⟶ Y) :
    (rightDualTensorIso Z Y).hom ≫ fᘁ ▷ (Zᘁ : C) = (Z ◁ f)ᘁ ≫ (rightDualTensorIso Z X).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc,
    rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv, Iso.hom_inv_id_assoc]

/-- The isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` are compatible with the associators. -/
theorem rightDualTensorIso_hom_associativity (X Y Z : C) :
    ((α_ X Y Z).hom)ᘁ ≫ (rightDualTensorIso (X ⊗ Y) Z).hom ≫
        (Zᘁ : C) ◁ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X (Y ⊗ Z)).hom ≫ (rightDualTensorIso Y Z).hom ▷ (Xᘁ : C) ≫
        (α_ (Zᘁ : C) (Yᘁ) (Xᘁ)).hom := by
  have h := rightDualTensorIso_inv_associativity X Y Z
  have hA : (((α_ X Y Z).hom)ᘁ ≫ (rightDualTensorIso (X ⊗ Y) Z).hom ≫
      (Zᘁ : C) ◁ (rightDualTensorIso X Y).hom) ≫
      ((Zᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso (X ⊗ Y) Z).inv ≫
        ((α_ X Y Z).inv)ᘁ) = 𝟙 _ := by
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc,
      ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  have hB : ((α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).inv ≫ (rightDualTensorIso Y Z).inv ▷ (Xᘁ : C) ≫
      (rightDualTensorIso X (Y ⊗ Z)).inv) ≫
      ((rightDualTensorIso X (Y ⊗ Z)).hom ≫ (rightDualTensorIso Y Z).hom ▷ (Xᘁ : C) ≫
        (α_ (Zᘁ : C) (Yᘁ) (Xᘁ)).hom) = 𝟙 _ := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id]
  rw [← Category.comp_id (((α_ X Y Z).hom)ᘁ ≫ _), ← hB, ← h, ← Category.assoc, hA,
    Category.id_comp]

/-- The isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and `𝟙ᘁ ≅ 𝟙` are compatible with the left
unitor. -/
theorem rightDualTensorIso_hom_left_unitality (X : C) :
    letI : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
    (ρ_ (Xᘁ : C)).inv = ((λ_ X).hom)ᘁ ≫ (rightDualTensorIso (𝟙_ C) X).hom ≫
      (Xᘁ : C) ◁ (rightDualUnitIso C).hom := by
  have h := rightDualTensorIso_inv_left_unitality X
  rw [← rightDualUnitIso_inv] at h
  rw [← cancel_mono (ρ_ (Xᘁ : C)).hom, Iso.inv_hom_id, h]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc,
    ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]

/-- The isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and `𝟙ᘁ ≅ 𝟙` are compatible with the right
unitor. -/
theorem rightDualTensorIso_hom_right_unitality (X : C) :
    letI : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
    (λ_ (Xᘁ : C)).inv = ((ρ_ X).hom)ᘁ ≫ (rightDualTensorIso X (𝟙_ C)).hom ≫
      (rightDualUnitIso C).hom ▷ (Xᘁ : C) := by
  have h := rightDualTensorIso_inv_right_unitality X
  rw [← rightDualUnitIso_inv] at h
  rw [← cancel_mono (λ_ (Xᘁ : C)).hom, Iso.inv_hom_id, h]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc,
    ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]

variable (C) in
/-- The right dual functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ` of a right rigid monoidal category is monoidal: its
tensorator is `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and its unit is `𝟙ᘁ ≅ 𝟙`. -/
@[instance_reducible]
def rightDualMonoidal : (rightDualFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (rightDualUnitIso C).op.mop
      μIso X Y := (rightDualTensorIso X Y).op.mop
      μIso_hom_natural_left f Z := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        (rightDualTensorIso_hom_natural_left f Z))
      μIso_hom_natural_right Z f := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        (rightDualTensorIso_hom_natural_right Z f))
      associativity X Y Z := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        ((Category.assoc _ _ _).trans
          ((rightDualTensorIso_hom_associativity X Y Z).trans (Category.assoc _ _ _).symm)))
      left_unitality X := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        ((rightDualTensorIso_hom_left_unitality X).trans (Category.assoc _ _ _).symm))
      right_unitality X := Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj
        ((rightDualTensorIso_hom_right_unitality X).trans (Category.assoc _ _ _).symm)) }

attribute [local instance] rightDualMonoidal

@[simp] theorem rightDualFunctor_μ (X Y : C) :
    Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop := rfl

@[simp] theorem rightDualFunctor_ε :
    Functor.LaxMonoidal.ε (rightDualFunctor C) = (rightDualUnitIso C).hom.op.mop := rfl

end Right

end CategoryTheory
