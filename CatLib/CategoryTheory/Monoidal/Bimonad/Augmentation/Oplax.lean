/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:09:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Interchange
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The comonoidal functor associated to a coalgebra in the lax center -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

namespace LaxCentralCoalgebra
variable [ComonObj H] (r : LaxCentralCoalgebra H)

def split (X Y : C) : H ⊗ (X ⊗ Y) ⟶ (H ⊗ X) ⊗ (H ⊗ Y) :=
  Δ[H] ▷ (X ⊗ Y) ≫ cross H (r.s X) Y

@[reassoc] theorem naturality {X Y U V : C} (f : X ⟶ U) (g : Y ⟶ V) :
    H ◁ (f ⊗ₘ g) ≫ r.split U V = r.split X Y ≫ (H ◁ f ⊗ₘ H ◁ g) := by
  rw [split,split,whisker_exchange_assoc,cross_right H H f g (r.natural f),assoc]

theorem left_step (X Y Z : C) :
    r.split (X ⊗ Y) Z ≫ r.split X Y ▷ (H ⊗ Z) =
      (Δ[H] ≫ Δ[H] ▷ H) ▷ ((X ⊗ Y) ⊗ Z) ≫
        cross (H ⊗ H) (r.s (X ⊗ Y)) Z ≫ cross H (r.s X) Y ▷ (H ⊗ Z) := by
  have w := cross_left Z Δ[H] (𝟙 H) (a := r.s (X ⊗ Y)) (b := r.s (X ⊗ Y)) (by simp)
  simp only [tensorHom_id,id_whiskerRight] at w
  rw [split,split,comp_whiskerRight,assoc,comp_whiskerRight,assoc,← assoc (cross _ _ _),← w,assoc]

theorem right_step (X Y Z : C) :
    r.split X (Y ⊗ Z) ≫ (H ⊗ X) ◁ r.split Y Z =
      (Δ[H] ≫ H ◁ Δ[H]) ▷ (X ⊗ Y ⊗ Z) ≫
        cross H (doubleCross (r.s X)) (Y ⊗ Z) ≫ (H ⊗ X) ◁ cross H (r.s Y) Z := by
  have w := cross_left (Y ⊗ Z) (𝟙 H) Δ[H] (a := r.s X)
    (b := doubleCross (r.s X)) (r.comul X).symm
  simp only [id_tensorHom,id_whiskerRight] at w
  rw [split,split,whiskerLeft_comp,assoc,comp_whiskerRight,assoc,← assoc (cross _ _ _),← w,assoc]

theorem associative (X Y Z : C) :
    r.split (X ⊗ Y) Z ≫ r.split X Y ▷ (H ⊗ Z) ≫ (α_ _ _ _).hom =
      H ◁ (α_ X Y Z).hom ≫ r.split X (Y ⊗ Z) ≫ (H ⊗ X) ◁ r.split Y Z := by
  rw [← assoc,r.left_step,r.right_step,assoc,assoc,r.rows,whisker_exchange_assoc,
    ComonObj.comul_assoc,← assoc Δ[H],comp_whiskerRight,tensorHom_def,assoc,assoc]
  simp only [comp_whiskerRight,assoc]

theorem left_unit (X : C) :
    (λ_ (H ⊗ X)).inv = H ◁ (λ_ X).inv ≫ r.split (𝟙_ C) X ≫
      (ε[H] ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) ▷ (H ⊗ X) := by
  have w := cross_left X ε[H] (𝟙 H) (a := r.s (𝟙_ C)) (b := r.s (𝟙_ C)) (by simp)
  simp only [tensorHom_id,id_whiskerRight] at w
  rw [split,assoc,comp_whiskerRight,← assoc (cross _ _ _),← w,assoc,
    ← comp_whiskerRight_assoc,ComonObj.counit_comul,cross,r.unit]
  monoidal

theorem right_unit (X : C) :
    (ρ_ (H ⊗ X)).inv = H ◁ (ρ_ X).inv ≫ r.split X (𝟙_ C) ≫
      (H ⊗ X) ◁ (ε[H] ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) := by
  have w := cross_left (𝟙_ C) (𝟙 H) ε[H] (a := r.s X) (b := (λ_ X).hom ≫ (ρ_ X).inv)
    (r.counit X).symm
  simp only [id_tensorHom,id_whiskerRight] at w
  rw [split,assoc,whiskerLeft_comp,← assoc (cross _ _ _),← w,assoc,
    ← comp_whiskerRight_assoc,ComonObj.comul_counit,cross]
  monoidal

@[instance_reducible] def oplax : (tensorLeft H).OplaxMonoidal where
  «η» := ε[H] ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom
  δ := r.split
  δ_natural_left {X Y} f Z := by
    have w := r.naturality f (𝟙 Z)
    rw [whiskerLeft_id,tensorHom_id,tensorHom_id] at w
    exact w.symm
  δ_natural_right {X Y} Z f := by
    have w := r.naturality (𝟙 Z) f
    rw [whiskerLeft_id,id_tensorHom,id_tensorHom] at w
    exact w.symm
  oplax_associativity := r.associative
  oplax_left_unitality := r.left_unit
  oplax_right_unitality := r.right_unit

end LaxCentralCoalgebra
end CatLib.Bimonad
