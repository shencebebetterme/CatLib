/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:40:45 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Flatten
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Serializing composite diagrams and structural maps -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k : Type u} [CommRing k] {t : k} {σ : Option k}

local notation "w" => word t σ
local notation "P" => prepend σ
local notation "L" => flatten t σ

/-- A morphism is encodable if, against every trailing row, it is a
linear combination of serial circuits of elementary moves. -/
def Encodes {X Y : Word t σ} (f : X ⟶ Y) : Prop :=
  ∀ l, Circuit (l := P X.boundary l) (m := P Y.boundary l)
    ((L X.boundary l).inv ≫ f ▷ w l ≫ (L Y.boundary l).hom)

namespace Encodes
variable {X Y Z : Word t σ} {f g : X ⟶ Y}

theorem id (X : Word t σ) : Encodes (𝟙 X) := by
  intro l
  erw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  exact .id _

theorem add (h : Encodes f) (e : Encodes g) : Encodes (f + g) := by
  intro l
  rw [MonoidalPreadditive.add_whiskerRight,Preadditive.add_comp,Preadditive.comp_add]
  exact .add (h l) (e l)

theorem zero (X Y : Word t σ) : Encodes (0 : X ⟶ Y) := by
  intro l
  erw [MonoidalPreadditive.zero_whiskerRight,Limits.zero_comp,Limits.comp_zero]
  exact .zero

theorem smul (c : k) (h : Encodes f) : Encodes (c • f) := by
  intro l
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  exact .smul c (h l)

theorem comp {g : Y ⟶ Z} (h : Encodes f) (e : Encodes g) : Encodes (f ≫ g) := by
  intro l
  have r := (h l).comp (e l)
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc] at r
  rw [comp_whiskerRight,Category.assoc]
  exact r

theorem right (h : Encodes f) (Z : Word t σ) : Encodes (f ▷ Z) := by
  intro l
  change Circuit (((L (.tensor X.boundary Z.boundary) l).inv) ≫ _ ≫
    (L (.tensor Y.boundary Z.boundary) l).hom)
  simp only [flatten,Iso.trans_inv,Iso.trans_hom,whiskerLeftIso_hom,whiskerLeftIso_inv,
    Category.assoc]
  erw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  exact h _

theorem left (Z : Word t σ) (h : Encodes f) : Encodes (Z ◁ f) := by
  intro l
  change Circuit (((L (.tensor Z.boundary X.boundary) l).inv) ≫ _ ≫
    (L (.tensor Z.boundary Y.boundary) l).hom)
  simp only [flatten,Iso.trans_inv,Iso.trans_hom,whiskerLeftIso_hom,whiskerLeftIso_inv,
    Category.assoc]
  erw [associator_naturality_middle_assoc,Iso.inv_hom_id_assoc,←whiskerLeft_comp_assoc,
    ←whiskerLeft_comp_assoc,Category.assoc (L X.boundary l).inv]
  exact (h l).prefix Z.boundary

theorem tensor {U V : Word t σ} {g : U ⟶ V} (h : Encodes f) (e : Encodes g) :
    Encodes (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact (h.right U).comp (e.left Y)

end Encodes
end CatLib.OrientedBrauer
