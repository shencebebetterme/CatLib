/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:22:46 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockNorm

/-! # Actions of a unit endomorphism on a multifusion block

A unit endomorphism acts from either side. On a block the two actions are
given by the components at its endpoints. Passing to a dual exchanges them.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.BlockMorita
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The natural endomorphism given by a scalar acting on the left. -/
def leftUnitAction (z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ z ▷ X ≫ (λ_ X).hom

/-- The natural endomorphism given by a scalar acting on the right. -/
def rightUnitAction (z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ z ≫ (ρ_ X).hom

theorem leftUnitAction_naturality (z : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ leftUnitAction z Y = leftUnitAction z X ≫ f := by
  simp only [leftUnitAction, leftUnitor_inv_naturality_assoc, Category.assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

theorem rightUnitAction_naturality (z : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ rightUnitAction z Y = rightUnitAction z X ≫ f := by
  simp only [rightUnitAction, rightUnitor_inv_naturality_assoc, Category.assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

theorem leftUnitAction_unit (z : 𝟙_ C ⟶ 𝟙_ C) : leftUnitAction z (𝟙_ C) = z := by
  simp [leftUnitAction, unitors_equal, unitors_inv_equal]

theorem rightUnitAction_unit (z : 𝟙_ C ⟶ 𝟙_ C) : rightUnitAction z (𝟙_ C) = z := by
  simp [rightUnitAction, ← unitors_equal, ← unitors_inv_equal]

theorem leftUnitAction_tensor (z : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    leftUnitAction z (X ⊗ Y) = leftUnitAction z X ▷ Y := by
  simp only [leftUnitAction, leftUnitor_tensor_inv, leftUnitor_tensor_hom, comp_whiskerRight,
    Category.assoc, whiskerRight_tensor, Iso.hom_inv_id_assoc]

theorem rightUnitAction_tensor (z : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    rightUnitAction z (X ⊗ Y) = X ◁ rightUnitAction z Y := by
  simp only [rightUnitAction, rightUnitor_tensor_inv, rightUnitor_tensor_hom, whiskerLeft_comp,
    Category.assoc, tensor_whiskerLeft, Iso.inv_hom_id_assoc]

section
variable (k : Type*) [Field k] [IsAlgClosed k]
    {D : Type*} [Category* D] [MultifusionCategory k D]
    {U : D} [Simple U] (u : Retract U (𝟙_ D))

theorem unitComponent_spec (z : 𝟙_ D ⟶ 𝟙_ D) :
    unitComponent k u (End.of z) • 𝟙 U = u.i ≫ z ≫ u.r := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (End U)) (split_of_isAlgClosed D k U)
  exact congrArg End.asHom (e.apply_symm_apply (End.of (u.i ≫ z ≫ u.r)))

theorem leftUnitAction_of_row {X : D} (hx : IsIso (u.i ▷ X)) (z : 𝟙_ D ⟶ 𝟙_ D) :
    leftUnitAction z X = unitComponent k u (End.of z) • 𝟙 X := by
  let : IsIso (u.i ▷ X) := hx
  have h : u.r ▷ X = inv (u.i ▷ X) := by
    apply (cancel_epi (u.i ▷ X)).mp
    rw [← comp_whiskerRight, u.retract, id_whiskerRight, IsIso.hom_inv_id]
  have eq := congrArg (fun f : U ⟶ U => f ▷ X) (unitComponent_spec k u z)
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, comp_whiskerRight, h] at eq
  have hz := congrArg (fun f => inv (u.i ▷ X) ≫ f ≫ (u.i ▷ X)) eq
  simpa [leftUnitAction, Linear.comp_smul, Linear.smul_comp, Category.assoc] using
    (congrArg (fun f => (λ_ X).inv ≫ f ≫ (λ_ X).hom) hz.symm)

theorem rightUnitAction_of_column {X : D} (hx : column u X) (z : 𝟙_ D ⟶ 𝟙_ D) :
    rightUnitAction z X = unitComponent k u (End.of z) • 𝟙 X := by
  let : IsIso (X ◁ u.i) := hx
  have h : X ◁ u.r = inv (X ◁ u.i) := by
    apply (cancel_epi (X ◁ u.i)).mp
    rw [← whiskerLeft_comp, u.retract, whiskerLeft_id, IsIso.hom_inv_id]
  have eq := congrArg (fun f : U ⟶ U => X ◁ f) (unitComponent_spec k u z)
  simp only [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, whiskerLeft_comp, h] at eq
  have hz := congrArg (fun f => inv (X ◁ u.i) ≫ f ≫ (X ◁ u.i)) eq
  simpa [rightUnitAction, Linear.comp_smul, Linear.smul_comp, Category.assoc] using
    (congrArg (fun f => (ρ_ X).inv ≫ f ≫ (ρ_ X).hom) hz.symm)

/-- The two actions agree across a cup, so the opposite endpoint acts on the dual. -/
theorem rightUnitAction_dual_of_row {X : D} [Simple X] (hx : IsIso (u.i ▷ X)) (z : 𝟙_ D ⟶ 𝟙_ D) :
    rightUnitAction z (Xᘁ : D) = unitComponent k u (End.of z) • 𝟙 _ := by
  let := simple_rightDual k X
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k (rightUnitAction z (Xᘁ : D))
  let cup : 𝟙_ D ⟶ X ⊗ (Xᘁ : D) := η_ X (Xᘁ)
  have le := leftUnitAction_naturality z cup
  have re := rightUnitAction_naturality z cup
  rw [leftUnitAction_tensor, leftUnitAction_of_row k u hx, leftUnitAction_unit] at le
  rw [rightUnitAction_tensor, ← hc, rightUnitAction_unit] at re
  have eq := le.trans re.symm
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    id_whiskerRight, Linear.comp_smul, Category.comp_id] at eq
  have hn : cup ≠ 0 := (exactPairing_maps_ne_zero X (Xᘁ) (id_nonzero X)).1
  rw [← hc, (smul_left_injective k hn eq)]

end
end CatLib.BlockMorita
