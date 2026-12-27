/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:54:49 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Mate identities adapted from quantum-topology 4934c65.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Mates for specified dual pairs

A relation on the two maps avoids choosing dual objects globally.
Composition, inverses, whiskering and coherence maps preserve it.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- To recognize a mate between two chosen right duals, compare its two evaluations. -/
theorem exactPairing_mate_of_cap {X Y D E : C} [ExactPairing X D] [ExactPairing Y E]
    (f : X ⟶ Y) (g : E ⟶ D) (h : g ▷ X ≫ ε_ X D = E ◁ f ≫ ε_ Y E) :
    @rightAdjointMate C _ _ X Y ⟨D⟩ ⟨E⟩ f = g := by
  let e := tensorRightHomEquiv E X D (𝟙_ C)
  apply (cancel_mono (λ_ D).inv).mp
  exact (@tensorRightHomEquiv_whiskerLeft_comp_evaluation C _ _ X Y ⟨D⟩ ⟨E⟩ f).symm.trans
    ((congrArg e h.symm).trans (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X E ⟨D⟩ g))

/-- The mate of reassociation reverses the order of the duals (BK 2.1.11). -/
theorem exactPairing_mate_associator {X Y Z D E F : C}
    [ExactPairing X D] [ExactPairing Y E] [ExactPairing Z F] :
    @rightAdjointMate C _ _ ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z))
      ⟨F ⊗ (E ⊗ D)⟩ ⟨(F ⊗ E) ⊗ D⟩ (α_ X Y Z).hom = (α_ F E D).hom := by
  apply exactPairing_mate_of_cap
  simp only [ExactPairing.tensor_evaluation]
  monoidal

end CatLib

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace ExactPairing

/-- For exact pairings `(X₁, Y₁)` and `(X₂, Y₂)`, a morphism `f : X₁ ⟶ X₂` between the left
partners and a morphism `g : Y₂ ⟶ Y₁` between the right partners are mates when the
evaluation of `(X₂, Y₂)` after `f` is the evaluation of `(X₁, Y₁)` after `g`. -/
def AreMates {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] (f : X₁ ⟶ X₂)
    (g : Y₂ ⟶ Y₁) : Prop :=
  Y₂ ◁ f ≫ ε_ X₂ Y₂ = g ▷ X₁ ≫ ε_ X₁ Y₁

namespace AreMates

variable {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
  [ExactPairing X₃ Y₃]

/-- The evaluation equation determines the map of right partners. -/
theorem right_eq {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    @rightAdjointMate C _ _ X₁ X₂ ⟨Y₁⟩ ⟨Y₂⟩ f = g :=
  CatLib.exactPairing_mate_of_cap f g (Eq.symm h)

/-- The evaluation equation determines the map of left partners. -/
theorem left_eq {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    @leftAdjointMate C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g = f := by
  have h' := @leftAdjointMate_comp_evaluation C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g
  apply (cancel_mono (ρ_ X₂).inv).mp
  let _ : HasLeftDual Y₂ := ⟨X₂⟩
  let _ : HasLeftDual Y₁ := ⟨X₁⟩
  exact (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y₂) (ᘁg)).symm.trans
    ((congrArg (tensorLeftHomEquiv X₁ X₂ Y₂ (𝟙_ C)) (h'.trans (Eq.symm h))).trans
      (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y₂) f))

/-- A morphism between the right partners of two exact pairings has at most one mate. -/
theorem ext {f f' : X₁ ⟶ X₂} {g g' : Y₂ ⟶ Y₁} (h : AreMates f g) (h' : AreMates f' g')
    (hg : g = g') : f = f' := by
  subst hg
  exact h.left_eq.symm.trans h'.left_eq

/-- Mates compose, in opposite orders. -/
theorem comp {f₁ : X₁ ⟶ X₂} {g₁ : Y₂ ⟶ Y₁} {f₂ : X₂ ⟶ X₃} {g₂ : Y₃ ⟶ Y₂}
    (h₁ : AreMates f₁ g₁) (h₂ : AreMates f₂ g₂) : AreMates (f₁ ≫ f₂) (g₂ ≫ g₁) := by
  unfold AreMates at h₁ h₂ ⊢
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂, whisker_exchange_assoc, h₁,
    comp_whiskerRight, Category.assoc]

/-- The inverses of two isomorphisms that are mates are mates. -/
theorem inv {f : X₁ ≅ X₂} {g : Y₂ ≅ Y₁} (h : AreMates f.hom g.hom) :
    AreMates f.inv g.inv := by
  unfold AreMates at h ⊢
  rw [← cancel_epi (g.hom ▷ X₂), ← comp_whiskerRight_assoc, g.hom_inv_id, id_whiskerRight,
    Category.id_comp, ← whisker_exchange_assoc, ← h, ← MonoidalCategory.whiskerLeft_comp_assoc,
    f.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Whiskering two mates on the right by an object and on the left by its partner gives
mates, for the tensor products of the pairings. -/
theorem whiskerRight {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    AreMates (X₁ := X₁ ⊗ X₃) (Y₁ := Y₃ ⊗ Y₁) (X₂ := X₂ ⊗ X₃) (Y₂ := Y₃ ⊗ Y₂) (f ▷ X₃)
      (Y₃ ◁ g) := by
  unfold AreMates at h ⊢
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ Y₃ ◁ ((Y₂ ◁ f ≫ ε_ X₂ Y₂) ▷ X₃) ⊗≫ ε_ X₃ Y₃ := by monoidal
    _ = _ := by rw [h]; monoidal

/-- Whiskering two mates on the left by an object and on the right by its partner gives
mates, for the tensor products of the pairings. -/
theorem whiskerLeft {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    AreMates (X₁ := X₃ ⊗ X₁) (Y₁ := Y₁ ⊗ Y₃) (X₂ := X₃ ⊗ X₂) (Y₂ := Y₂ ⊗ Y₃) (X₃ ◁ f)
      (g ▷ Y₃) := by
  unfold AreMates at h ⊢
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ Y₂ ◁ ((Y₃ ⊗ X₃) ◁ f ≫ ε_ X₃ Y₃ ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by monoidal
    _ = 𝟙 _ ⊗≫ Y₂ ◁ (ε_ X₃ Y₃ ▷ X₁) ⊗≫ (Y₂ ◁ f ≫ ε_ X₂ Y₂) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Y₂ ◁ (ε_ X₃ Y₃ ▷ X₁) ≫ g ▷ (𝟙_ C ⊗ X₁)) ⊗≫ ε_ X₁ Y₁ := by
      rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end AreMates

variable {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
  [ExactPairing X₃ Y₃]

/-- The associators of the left partners and of the right partners of three exact pairings
are mates. -/
theorem areMates_associator :
    AreMates (X₁ := (X₁ ⊗ X₂) ⊗ X₃) (Y₁ := Y₃ ⊗ Y₂ ⊗ Y₁) (X₂ := X₁ ⊗ X₂ ⊗ X₃)
      (Y₂ := (Y₃ ⊗ Y₂) ⊗ Y₁) (α_ X₁ X₂ X₃).hom (α_ Y₃ Y₂ Y₁).hom := by
  have h := @rightAdjointMate_comp_evaluation C _ _ ((X₁ ⊗ X₂) ⊗ X₃) (X₁ ⊗ (X₂ ⊗ X₃))
    ⟨Y₃ ⊗ (Y₂ ⊗ Y₁)⟩ ⟨(Y₃ ⊗ Y₂) ⊗ Y₁⟩ (α_ X₁ X₂ X₃).hom
  rw [CatLib.exactPairing_mate_associator] at h
  exact h.symm

/-- The left unitor of the left partner and the inverse of the right unitor of the right
partner of an exact pairing are mates. -/
theorem areMates_leftUnitor :
    AreMates (X₁ := 𝟙_ C ⊗ X₁) (Y₁ := Y₁ ⊗ 𝟙_ C) (λ_ X₁).hom (ρ_ Y₁).inv := by
  unfold AreMates
  have h : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  simp only [ExactPairing.tensor_evaluation, h]
  monoidal

/-- The right unitor of the left partner and the inverse of the left unitor of the right
partner of an exact pairing are mates. -/
theorem areMates_rightUnitor :
    AreMates (X₁ := X₁ ⊗ 𝟙_ C) (Y₁ := 𝟙_ C ⊗ Y₁) (ρ_ X₁).hom (λ_ Y₁).inv := by
  unfold AreMates
  have h : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  simp only [ExactPairing.tensor_evaluation, h]
  monoidal

/-- The left adjoint mate of a morphism, for chosen left duals, is its mate. -/
theorem areMates_leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    AreMates (ᘁf) f :=
  leftAdjointMate_comp_evaluation f

/-- The comparison of two left duals of an object is the mate of the identity. -/
theorem areMates_leftDualIso_hom {X X' Y : C} (p : ExactPairing X Y) (p' : ExactPairing X' Y) :
    AreMates (leftDualIso p p').hom (𝟙 Y) :=
  @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X'⟩ ⟨X⟩ (𝟙 Y)

/-- The inverse of the comparison of two left duals of an object is the mate of the
identity. -/
theorem areMates_leftDualIso_inv {X X' Y : C} (p : ExactPairing X Y) (p' : ExactPairing X' Y) :
    AreMates (leftDualIso p p').inv (𝟙 Y) :=
  @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X⟩ ⟨X'⟩ (𝟙 Y)

end ExactPairing

end CategoryTheory
