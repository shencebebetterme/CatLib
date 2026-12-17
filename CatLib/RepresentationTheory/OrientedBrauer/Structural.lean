/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:41:22 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Encoding
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Associators and unitors disappear on flattening -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer.Encodes
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable {k : Type u} [CommRing k] {t : k} {σ : Option k}

local notation "w" => word t σ
local notation "L" => flatten t σ

private theorem both {X Y : Word t σ} (e : X ≅ Y) (l : List Bool)
    {r : List Bool} (a : X ⊗ w l ≅ w r) (b : Y ⊗ w l ≅ w r)
    (h : e.hom ▷ w l ≫ b.hom = a.hom) :
    Circuit (a.inv ≫ e.hom ▷ w l ≫ b.hom) ∧ Circuit (b.inv ≫ e.inv ▷ w l ≫ a.hom) := by
  constructor
  · rw [h,Iso.inv_hom_id]
    exact .id _
  · rw [← h,← comp_whiskerRight_assoc,e.inv_hom_id,id_whiskerRight,
      Category.id_comp,Iso.inv_hom_id]
    exact .id _

theorem associator (X Y Z : Word t σ) :
    Encodes (α_ X Y Z).hom ∧ Encodes (α_ X Y Z).inv := by
  have eq (l : List Bool) :
      (α_ X Y Z).hom ▷ w l ≫
        (L (.tensor X.boundary (.tensor Y.boundary Z.boundary)) l).hom =
        (L (.tensor (.tensor X.boundary Y.boundary) Z.boundary) l).hom := by
    simp only [flatten, Iso.trans_hom, whiskerLeftIso_hom, prepend]
    monoidal
  exact ⟨fun l => (both (α_ X Y Z) l _ _ (eq l)).1,
    fun l => (both (α_ X Y Z) l _ _ (eq l)).2⟩

theorem leftUnitor (X : Word t σ) :
    Encodes (λ_ X).hom ∧ Encodes (λ_ X).inv := by
  have eq (l : List Bool) :
      (λ_ X).hom ▷ w l ≫ (L X.boundary l).hom =
        (L (.tensor .empty X.boundary) l).hom := by
    simp only [flatten, Iso.trans_hom, whiskerLeftIso_hom]
    monoidal
  exact ⟨fun l => (both (λ_ X) l _ _ (eq l)).1, fun l => (both (λ_ X) l _ _ (eq l)).2⟩

theorem rightUnitor (X : Word t σ) :
    Encodes (ρ_ X).hom ∧ Encodes (ρ_ X).inv := by
  have eq (l : List Bool) :
      (ρ_ X).hom ▷ w l ≫ (L X.boundary l).hom =
        (L (.tensor X.boundary .empty) l).hom := by
    simp only [flatten, Iso.trans_hom, whiskerLeftIso_hom, prepend]
    monoidal
  exact ⟨fun l => (both (ρ_ X) l _ _ (eq l)).1, fun l => (both (ρ_ X) l _ _ (eq l)).2⟩

end CatLib.OrientedBrauer.Encodes
