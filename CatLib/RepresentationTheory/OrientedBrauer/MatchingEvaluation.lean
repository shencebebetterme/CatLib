/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:42:35 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.MatchingDiagram

/-! # Evaluating matching diagrams on singleton rows

The position of each partner is read off the permutation of the row.
Consequently evaluation takes canonical matchings to distinct basis
vectors, even at the exceptional integral parameters.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory BraidedCategory PartitionDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {X Y Z X' Y' Z' : C}

@[reassoc] theorem exchange_tensor (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    exchange X Y Z ≫ (g ⊗ₘ f ⊗ₘ h) =
      (f ⊗ₘ g ⊗ₘ h) ≫ exchange X' Y' Z' := by
  rw [exchange, exchange, Category.assoc, Category.assoc, ← associator_naturality,
    ← Category.assoc _ _ (α_ _ _ _).hom, whiskerRight_comp_tensorHom,
    ← braiding_naturality, associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc]

omit [SymmetricCategory C] in
theorem create_tensor (c : 𝟙_ C ⟶ X ⊗ Y) (a : 𝟙_ C ⟶ Z)
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    a ≫ create c Z ≫ (f ⊗ₘ g ⊗ₘ h) =
      (λ_ (𝟙_ C)).inv ≫ ((c ≫ (f ⊗ₘ g)) ⊗ₘ (a ≫ h)) ≫ (α_ X' Y' Z').hom := by
  rw [create, Category.assoc, Category.assoc, ← associator_naturality,
    whiskerRight_comp_tensorHom_assoc, leftUnitor_inv_naturality_assoc,
    whiskerLeft_comp_tensorHom_assoc]

end

variable {k : Type} [Field k] (t : k) (σ : Option k) (u : ∀ h : σ.isSome, σ.get h = 1)
local notation "F" => evaluatePoints t σ u

def strandIso (x : Bool) : (F).obj (strand t σ x) ≅ point t := by
  cases σ <;> cases x <;> exact Iso.refl _

def wordIso : ∀ l : List Bool, (F).obj (word t σ l) ≅ placeRow t l
  | [] => Iso.refl _
  | x :: l => strandIso t σ u x ⊗ᵢ wordIso l

theorem wordIso_cons (x : Bool) (l : List Bool) :
    (wordIso t σ u (x :: l)).hom =
      ((strandIso t σ u x).hom ⊗ₘ (wordIso t σ u l).hom) := rfl

theorem map_left (X : Word t σ) {Y Z : Word t σ} (f : Y ⟶ Z) :
    (F).map (X ◁ f) = (F).obj X ◁ (F).map f := by
  obtain ⟨f⟩ := f
  rfl

theorem map_exchange (X Y Z : Word t σ) :
    (F).map (exchange X Y Z) = exchange ((F).obj X) ((F).obj Y) ((F).obj Z) := by rfl

theorem map_create {X Y : Word t σ} (f : 𝟙_ _ ⟶ X ⊗ Y) (Z : Word t σ) :
    (F).map (create f Z) = create (X := (F).obj X) (Y := (F).obj Y) ((F).map f) ((F).obj Z) := by
  obtain ⟨f⟩ := f
  rfl

theorem map_cup (x : Bool) :
    (F).map (strandPair t σ x).coevaluation' ≫
      ((strandIso t σ u x).hom ⊗ₘ (strandIso t σ u (dualColor σ x)).hom) = pointCup t := by
  cases σ with
  | none =>
    cases x
    · change (pointCup t ≫ (β_ (point t) (point t)).inv) ≫
        (𝟙 (point t) ⊗ₘ 𝟙 (point t)) = _
      rw [id_tensorHom, whiskerLeft_id, Category.comp_id, ← SymmetricCategory.braiding_swap_eq_inv_braiding, cup_swap]
    · change pointCup t ≫ (𝟙 (point t) ⊗ₘ 𝟙 (point t)) = _
      rw [id_tensorHom, whiskerLeft_id, Category.comp_id]
  | some s =>
    cases x <;>
      change (pointCup t ≫ (𝟙 (point t) ⊗ₘ 𝟙 (point t))) ≫
        (𝟙 (point t) ⊗ₘ 𝟙 (point t)) = _ <;>
      rw [id_tensorHom, whiskerLeft_id, Category.comp_id, Category.comp_id]

end CatLib.OrientedBrauer
