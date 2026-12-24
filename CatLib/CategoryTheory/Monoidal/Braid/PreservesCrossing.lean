/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:44:17 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Testing preservation of braidings on generators

For a strong monoidal functor the braiding equation is automatic at
the unit and propagates across tensor products in each argument.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The braided functor diagram on two specified objects. -/
def PreservesCrossing (X Y : C) : Prop :=
  μ F X Y ≫ F.map (β_ X Y).hom =
    (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X

namespace PreservesCrossing

theorem unit_left (Y : C) : PreservesCrossing F (𝟙_ C) Y := by
  unfold PreservesCrossing
  apply (cancel_epi (ε F ▷ F.obj Y)).mp
  apply (cancel_mono (F.map (ρ_ Y).hom)).mp
  simp only [Category.assoc, ← F.map_comp, braiding_rightUnitor, ← left_unitality,
    braiding_naturality_left_assoc, ← right_unitality]

theorem unit_right (X : C) : PreservesCrossing F X (𝟙_ C) := by
  unfold PreservesCrossing
  apply (cancel_epi (F.obj X ◁ ε F)).mp
  apply (cancel_mono (F.map (λ_ X).hom)).mp
  simp only [Category.assoc, ← F.map_comp, braiding_leftUnitor, ← right_unitality,
    braiding_naturality_right_assoc, ← left_unitality]

variable {F} {X Y Z : C}

@[reassoc] theorem left (h : PreservesCrossing F X Y) (Z : D) :
    Z ◁ μ F X Y ≫ Z ◁ F.map (β_ X Y).hom =
      Z ◁ (β_ (F.obj X) (F.obj Y)).hom ≫ Z ◁ μ F Y X := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, show _ = _ from h]

@[reassoc] theorem right (h : PreservesCrossing F X Y) (Z : D) :
    μ F X Y ▷ Z ≫ F.map (β_ X Y).hom ▷ Z =
      (β_ (F.obj X) (F.obj Y)).hom ▷ Z ≫ μ F Y X ▷ Z := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, show _ = _ from h]

theorem tensor_left (h : PreservesCrossing F X Z) (k : PreservesCrossing F Y Z) :
    PreservesCrossing F (X ⊗ Y) Z := by
  unfold PreservesCrossing
  apply (cancel_epi (μ F X Y ▷ F.obj Z)).mp
  rw [braiding_tensor_left_hom, F.map_comp, F.map_comp, F.map_comp, F.map_comp]
  simp only [Category.assoc, associativity_assoc, ← μ_natural_right_assoc, k.left_assoc,
    associativity_inv_assoc, ← μ_natural_left_assoc,
    h.right_assoc, associativity, braiding_naturality_left_assoc,
    braiding_tensor_left_hom]

theorem tensor_right (h : PreservesCrossing F X Y) (k : PreservesCrossing F X Z) :
    PreservesCrossing F X (Y ⊗ Z) := by
  unfold PreservesCrossing
  apply (cancel_epi (F.obj X ◁ μ F Y Z)).mp
  rw [braiding_tensor_right_hom, F.map_comp, F.map_comp, F.map_comp, F.map_comp]
  simp only [Category.assoc, associativity_inv_assoc, ← μ_natural_left_assoc, h.right_assoc,
    associativity_assoc, ← μ_natural_right_assoc,
    k.left_assoc, associativity_inv, braiding_naturality_right_assoc,
    braiding_tensor_right_hom]

/-- Transport across isomorphisms, or more generally retracts. -/
theorem retract {A B : C} (h : PreservesCrossing F X Y)
    (i : A ⟶ X) (p : X ⟶ A) (ip : i ≫ p = 𝟙 A)
    (j : B ⟶ Y) (q : Y ⟶ B) (jq : j ≫ q = 𝟙 B) : PreservesCrossing F A B := by
  unfold PreservesCrossing at *
  have e := congrArg (fun t => (F.map i ⊗ₘ F.map j) ≫ t ≫ F.map (q ⊗ₘ p)) h
  simp only [Category.assoc, μ_natural_assoc, ← F.map_comp, braiding_naturality_assoc,
    F.map_id, tensorHom_comp_tensorHom, ip, jq, id_tensorHom_id,
    Category.comp_id] at e
  exact e

end PreservesCrossing

/-- Closure under the unit, tensor products and direct summands. -/
inductive TensorClosure (P : C → Prop) : C → Prop
  | of (X : C) : P X → TensorClosure P X
  | unit : TensorClosure P (𝟙_ C)
  | tensor {X Y} : TensorClosure P X → TensorClosure P Y → TensorClosure P (X ⊗ Y)
  | retract {A X} (i : A ⟶ X) (p : X ⟶ A) (ip : i ≫ p = 𝟙 A) :
      TensorClosure P X → TensorClosure P A

/-- Testing the braiding only on generators suffices also after passing
to the idempotent completion of their tensor closure. -/
theorem preservesCrossing_of_generators {P : C → Prop}
    (h : ∀ X Y, P X → P Y → PreservesCrossing F X Y)
    {A B : C} (a : TensorClosure P A) (b : TensorClosure P B) : PreservesCrossing F A B := by
  induction a with
  | of X hx =>
    induction b with
    | of Y hy => exact h X Y hx hy
    | unit => exact .unit_right _ _
    | tensor _ _ g k => exact g.tensor_right k
    | retract i p ip _ g => exact g.retract (𝟙 X) (𝟙 X) (Category.id_comp _) i p ip
  | unit => exact .unit_left _ _
  | tensor _ _ g k => exact g.tensor_left k
  | retract i p ip _ g => exact g.retract i p ip (𝟙 B) (𝟙 B) (Category.id_comp _)

end CatLib
