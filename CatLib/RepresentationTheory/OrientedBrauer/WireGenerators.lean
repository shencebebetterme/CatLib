/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:43:17 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.WireCrossing

/-! # Cups, caps and forms as row operations -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer.Encodes
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable {k : Type u} [CommRing k] (t : k) (σ : Option k)
local notation "w" => word t σ
local notation "V" => strand t σ
local notation "X" => positive t σ
local notation "Y" => negative t σ

theorem cup_chart :
    η_ X Y ≫ ((atomIso t σ true).hom ⊗ₘ (atomIso t σ false).hom) =
      (strandPair t σ true).coevaluation' := by
  cases σ with
  | none =>
    change η_ _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
    rw [id_tensorHom_id, Category.comp_id]
    rfl
  | some s =>
    change η_ _ _ ≫ (𝟙 _ ⊗ₘ (formIso t (σ := some s) rfl).inv) = _
    rw [id_tensorHom]
    rfl

theorem cup : Encodes (η_ X Y) := by
  intro l
  change Circuit (l := l) (m := true :: dualColor σ true :: l)
    ((λ_ (w l)).inv ≫ η_ X Y ▷ w l ≫ (twoChart t σ true false l).hom)
  rw [twoChart_hom]
  erw [← comp_whiskerRight_assoc,cup_chart]
  exact Circuit.step (t := t) (σ := σ) (.cup true l)

theorem cap_chart :
    ((atomIso t σ false).inv ⊗ₘ (atomIso t σ true).inv) ≫ ε_ X Y =
      (strandPair t σ true).evaluation' := by
  cases σ with
  | none =>
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ ε_ (positive t none) (negative t none) = _
    rw [id_tensorHom_id, Category.id_comp]
    rfl
  | some s =>
    change ((formIso t (σ := some s) rfl).hom ⊗ₘ 𝟙 _) ≫
      ε_ (positive t (some s)) (negative t (some s)) = _
    rw [tensorHom_id]
    rfl

theorem cap : Encodes (ε_ X Y) := by
  intro l
  have eq : (twoChart t σ false true l).inv =
      (α_ (V (dualColor σ true)) (V true) (w l)).inv ≫
      ((atomIso t σ false).inv ⊗ₘ (atomIso t σ true).inv) ▷ w l := by
    apply (cancel_epi (twoChart t σ false true l).hom).mp
    rw [Iso.hom_inv_id,twoChart_hom,Category.assoc]
    erw [Iso.hom_inv_id_assoc,← comp_whiskerRight,tensorHom_comp_tensorHom,
      Iso.hom_inv_id, Iso.hom_inv_id,id_tensorHom_id,id_whiskerRight]
  change Circuit (l := dualColor σ true :: true :: l) (m := l)
    ((twoChart t σ false true l).inv ≫ ε_ X Y ▷ w l ≫ (λ_ (w l)).hom)
  rw [eq,Category.assoc]
  erw [← comp_whiskerRight_assoc,cap_chart]
  have g := (Circuit.step (t := t) (σ := σ) (.swap (dualColor σ true) true l)).comp
    (.step (.cap true (dualColor σ true) rfl l))
  rw [Gate.run,Gate.run,exchange_cap,OrientedBrauer.cap,SymmetricCategory.symmetry_assoc] at g
  exact g

theorem form (h : σ.isSome) :
    Encodes (formIso t h).hom ∧ Encodes (formIso t h).inv := by
  cases σ with
  | none => contradiction
  | some s =>
    constructor
    · intro l
      change Circuit (l := true :: l) (m := true :: l) (𝟙 _ ≫
        (formIso t h).hom ▷ word t (some s) l ≫ (formIso t h).inv ▷ word t (some s) l)
      rw [Category.id_comp,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight]
      exact .id _
    · intro l
      change Circuit (l := true :: l) (m := true :: l) ((formIso t h).hom ▷ word t (some s) l ≫
        (formIso t h).inv ▷ word t (some s) l ≫ 𝟙 _)
      rw [Category.comp_id,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight]
      exact .id _

end CatLib.OrientedBrauer.Encodes
