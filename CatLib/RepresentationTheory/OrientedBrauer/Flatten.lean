/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:39:50 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Circuit
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Reading parenthesized tensor words as rows

Flattening reassociates a word against an arbitrary continuation.
For the signed presentation it also uses the form to identify
negative strands with positive ones.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k : Type u} [CommRing k] (t : k) (σ : Option k)

/-- Prepend a boundary to a row. -/
def prepend : Boundary → List Bool → List Bool
  | .up, l => true :: l
  | .down, l => dualColor σ true :: l
  | .empty, l => l
  | .tensor a b, l => prepend a (prepend b l)

/-- The chosen orientation of a negative endpoint. -/
def downIso : negative t σ ≅ strand t σ (dualColor σ true) := by
  cases σ with
  | none => exact Iso.refl _
  | some s => exact (formIso t (σ := some s) rfl).symm

local notation "w" => word t σ
local notation "P" => prepend σ

/-- The canonical isomorphism to the right-associated tensor word. -/
def flatten : ∀ (a : Boundary) (l : List Bool),
    (⟨a⟩ : Word t σ) ⊗ w l ≅ w (P a l)
  | .up, _ => Iso.refl _
  | .down, l => whiskerRightIso (downIso t σ) (w l)
  | .empty, l => λ_ (w l)
  | .tensor a b, l => (α_ (⟨a⟩ : Word t σ) ⟨b⟩ (w l)) ≪≫
      whiskerLeftIso _ (flatten b l) ≪≫ flatten a (P b l)

variable {t σ}

/-- Whiskering by a word preserves the class of linear circuits. -/
theorem Circuit.prefix (a : Boundary) {l m : List Bool} {g : w l ⟶ w m}
    (h : Circuit (t := t) (σ := σ) (l := l) (m := m) g) :
    Circuit (l := P a l) (m := P a m) ((flatten t σ a l).inv ≫
      (⟨a⟩ : Word t σ) ◁ g ≫ (flatten t σ a m).hom) := by
  induction a generalizing l m with
  | empty =>
    change Circuit ((λ_ (w l)).inv ≫ 𝟙_ (Word t σ) ◁ g ≫ (λ_ (w m)).hom)
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
    exact h
  | up =>
    change Circuit (l := true :: l) (m := true :: m)
      (𝟙 _ ≫ strand t σ true ◁ g ≫ 𝟙 _)
    rw [Category.id_comp,Category.comp_id]
    exact h.under true
  | down =>
    simp only [flatten,whiskerRightIso_inv,whiskerRightIso_hom]
    erw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight,Category.comp_id]
    exact h.under (dualColor σ true)
  | tensor a b ha hb =>
    simp only [flatten,Iso.trans_hom,Iso.trans_inv,whiskerLeftIso_hom,whiskerLeftIso_inv,
      Category.assoc]
    erw [associator_naturality_right_assoc,Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    rw [Category.assoc (flatten t σ b l).inv]
    exact ha (hb h)

end CatLib.OrientedBrauer
