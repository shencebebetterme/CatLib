/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:31:23 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.WireExchange

/-! # Reversing the ends of a paired strand -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

universe u
variable {k : Type u} [CommRing k]

theorem cup_sign {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (X : C) [p : ExactPairing X X] (s : k)
    (h : (β_ X X).hom ≫ ε_ X X = s • ε_ X X) :
    η_ X X ≫ (β_ X X).hom = s • η_ X X := by
  let q := exactPairing_swap X X
  let : ExactPairing X X := p
  have he : p.evaluation' = s • q.evaluation' := by
    change ε_ X X = s • ((β_ X X).hom ≫ ε_ X X)
    rw [← Linear.comp_smul, ← h, SymmetricCategory.symmetry_assoc]
  have eq : q.coevaluation' = s • p.coevaluation' := by
    apply (tensorRightHomEquiv (𝟙_ C) X X X).symm.injective
    change q.coevaluation' ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ p.evaluation' ≫ (ρ_ _).hom =
      (s • p.coevaluation') ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ p.evaluation' ≫ (ρ_ _).hom
    conv_lhs => rw [he]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, reassoc_of% q.evaluation_coevaluation',
      reassoc_of% p.evaluation_coevaluation']
  have b : (β_ X X).hom = (β_ X X).inv := by
    apply (cancel_mono (β_ X X).hom).mp
    rw [SymmetricCategory.symmetry, Iso.inv_hom_id]
  rw [b]
  exact eq

variable (t : k) (σ : Option k)

omit [CommRing k] in
theorem dualColor_eq {x y : Bool} (h : y = dualColor σ x) : x = dualColor σ y := by
  rw [h,dualColor_dualColor]

/-- The same exact pairing with both colors explicit. -/
@[instance_reducible] def pair {x y : Bool} (h : y = dualColor σ x) :
    ExactPairing (strand t σ x) (strand t σ y) := by
  subst y
  exact strandPair t σ x

/-- The cap whose inputs are in the same order as the cup outputs. -/
def cap {x y : Bool} (h : y = dualColor σ x) :
    strand t σ x ⊗ strand t σ y ⟶ 𝟙_ (Word t σ) :=
  (β_ _ _).hom ≫ (pair t σ h).evaluation'

theorem cap_reverse {x y : Bool} (h : y = dualColor σ x) (g : x = dualColor σ y) :
    cap t σ h = σ.getD 1 • (pair t σ g).evaluation' := by
  subst y
  cases σ with
  | none =>
    cases x
    · change (β_ _ _).hom ≫ (β_ _ _).hom ≫ ε_ (positive t none) (negative t none) =
        (1:k) • ε_ (positive t none) (negative t none)
      rw [SymmetricCategory.symmetry_assoc, one_smul]
    · exact (one_smul k _).symm
  | some s =>
    have sign := signed t (σ := some s) rfl
    rw [tensorHom_id] at sign
    cases x <;> exact sign

theorem cup_reverse {x y : Bool} (h : y = dualColor σ x) (g : x = dualColor σ y) :
    (pair t σ h).coevaluation' ≫ (β_ _ _).hom = σ.getD 1 • (pair t σ g).coevaluation' := by
  subst y
  cases σ with
  | none =>
    cases x
    · change (η_ (positive t none) (negative t none) ≫ (β_ _ _).inv) ≫ (β_ _ _).hom =
        (1:k) • η_ (positive t none) (negative t none)
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, one_smul]
    · have h : (β_ (positive t none) (negative t none)).hom = (β_ _ _).inv := by
        apply (cancel_mono (β_ (negative t none) (positive t none)).hom).mp
        rw [SymmetricCategory.symmetry, Iso.inv_hom_id]
      erw [h, one_smul]
      rfl
  | some s =>
    have sign := signed t (σ := some s) rfl
    rw [tensorHom_id] at sign
    let := exactPairingCongrRight (X := positive t (some s)) (formIso t (σ := some s) rfl)
    have c := cup_sign (positive t (some s)) s sign
    cases x <;> exact c

theorem cup_cap {x y : Bool} (h : y = dualColor σ x) :
    (pair t σ h).coevaluation' ≫ cap t σ h = t • 𝟙 (𝟙_ (Word t σ)) := by
  subst y
  cases σ with
  | none =>
    cases x
    · change (η_ (positive t none) (negative t none) ≫ (β_ _ _).inv) ≫
        (β_ _ _).hom ≫ (β_ _ _).hom ≫ ε_ (positive t none) (negative t none) = _
      rw [Category.assoc, Iso.inv_hom_id_assoc, circle]
    · exact circle t none
  | some s =>
    let X := positive t (some s)
    let Y := negative t (some s)
    let e := formIso t (σ := some s) rfl
    have eq : (η_ X Y ≫ X ◁ e.inv) ≫ (β_ X X).hom ≫ e.hom ▷ X ≫ ε_ X Y =
        t • 𝟙 (𝟙_ (Word t (some s))) := by
      rw [Category.assoc, braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
        e.inv_hom_id, id_whiskerRight, Category.id_comp]
      exact circle t (some s)
    cases x <;> exact eq

end CatLib.OrientedBrauer
