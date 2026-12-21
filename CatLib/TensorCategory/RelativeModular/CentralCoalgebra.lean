/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:14:58 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Interchange

/-! # Splitting a central coalgebra across a tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]


def unitCross (X : C) : X ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ X := (ρ_ X).hom ≫ (λ_ X).inv

/-- A coalgebra with a right half-braiding. -/
structure Central (H : C) [ComonObj H] where
  s (X : C) : X ⊗ H ≅ H ⊗ X
  natural {X Y : C} (f : X ⟶ Y) : f ▷ H ≫ (s Y).hom = (s X).hom ≫ H ◁ f
  tensor (X Y : C) : (s (X ⊗ Y)).hom =
    (α_ _ _ _).hom ≫ X ◁ (s Y).hom ≫ (α_ _ _ _).inv ≫ (s X).hom ▷ Y ≫ (α_ _ _ _).hom
  unit : (s (𝟙_ C)).hom = (λ_ H).hom ≫ (ρ_ H).inv
  comul (X : C) : X ◁ Δ[H] ≫ twice (s X).hom = (s X).hom ≫ Δ[H] ▷ X
  counit (X : C) : X ◁ ε[H] ≫ unitCross X = (s X).hom ≫ ε[H] ▷ X

namespace Central
variable {H : C} [ComonObj H] (r : Central H)

def split (X Y : C) : (X ⊗ Y) ⊗ H ⟶ (X ⊗ H) ⊗ (Y ⊗ H) :=
  (X ⊗ Y) ◁ Δ[H] ≫ cross X (r.s Y).hom H

@[reassoc] theorem naturality {X Y U V : C} (f : X ⟶ U) (g : Y ⟶ V) :
    (f ⊗ₘ g) ▷ H ≫ r.split U V = r.split X Y ≫ (f ▷ H ⊗ₘ g ▷ H) := by
  rw [split,split,← whisker_exchange_assoc,cross_left _ f g (r.natural g),assoc]

theorem left_step (X Y Z : C) :
    r.split (X ⊗ Y) Z ≫ r.split X Y ▷ (Z ⊗ H) =
      ((X ⊗ Y) ⊗ Z) ◁ (Δ[H] ≫ Δ[H] ▷ H) ≫
        cross (X ⊗ Y) (twice (r.s Z).hom) H ≫ cross X (r.s Y).hom H ▷ (Z ⊗ H) := by
  have w := cross_right (X ⊗ Y) Z Δ[H] (𝟙 H) (r.comul Z)
  simp only [tensorHom_id,whiskerLeft_id] at w
  rw [split,split,comp_whiskerRight,assoc,whiskerLeft_comp,assoc,← assoc (cross _ _ _),← w,assoc]

theorem right_step (X Y Z : C) :
    r.split X (Y ⊗ Z) ≫ (X ⊗ H) ◁ r.split Y Z =
      (X ⊗ Y ⊗ Z) ◁ (Δ[H] ≫ H ◁ Δ[H]) ≫
        cross X (r.s (Y ⊗ Z)).hom (H ⊗ H) ≫ (X ⊗ H) ◁ cross Y (r.s Z).hom H := by
  have w := cross_right X (Y ⊗ Z) (𝟙 H) Δ[H] (a := (r.s (Y ⊗ Z)).hom)
    (b := (r.s (Y ⊗ Z)).hom) (by simp)
  simp only [id_tensorHom,whiskerLeft_id] at w
  rw [split,split,whiskerLeft_comp,assoc,whiskerLeft_comp,assoc,← assoc (cross _ _ _),← w,assoc]

theorem associative (X Y Z : C) :
    r.split (X ⊗ Y) Z ≫ r.split X Y ▷ (Z ⊗ H) ≫ (α_ _ _ _).hom =
      (α_ X Y Z).hom ▷ H ≫ r.split X (Y ⊗ Z) ≫ (X ⊗ H) ◁ r.split Y Z := by
  rw [← assoc,r.left_step,r.right_step,assoc,assoc,rows (fun W => (r.s W).hom) r.tensor,
    ← whisker_exchange_assoc,ComonObj.comul_assoc,← assoc Δ[H],whiskerLeft_comp,
    tensorHom_def',assoc,assoc]
  simp only [whiskerLeft_comp,assoc]

theorem left_unit (X : C) :
    (λ_ (X ⊗ H)).inv = (λ_ X).inv ▷ H ≫ r.split (𝟙_ C) X ≫
      ((𝟙_ C) ◁ ε[H] ≫ (ρ_ (𝟙_ C)).hom) ▷ (X ⊗ H) := by
  have w := cross_right (𝟙_ C) X ε[H] (𝟙 H) (r.counit X)
  simp only [tensorHom_id,whiskerLeft_id] at w
  rw [split,assoc,comp_whiskerRight,← assoc (cross _ _ _),← w,assoc,
    ← whiskerLeft_comp_assoc,ComonObj.counit_comul,cross,unitCross]
  monoidal

theorem right_unit (X : C) :
    (ρ_ (X ⊗ H)).inv = (ρ_ X).inv ▷ H ≫ r.split X (𝟙_ C) ≫
      (X ⊗ H) ◁ ((𝟙_ C) ◁ ε[H] ≫ (ρ_ (𝟙_ C)).hom) := by
  have w := cross_right X (𝟙_ C) (𝟙 H) ε[H] (a := (r.s (𝟙_ C)).hom)
    (b := (r.s (𝟙_ C)).hom) (by simp)
  simp only [id_tensorHom,whiskerLeft_id] at w
  rw [split,assoc,whiskerLeft_comp,← assoc (cross _ _ _),← w,assoc,
    ← whiskerLeft_comp_assoc,ComonObj.comul_counit,cross,r.unit]
  monoidal

@[instance_reducible] def oplax : (tensorRight H).OplaxMonoidal where
  «η» := (𝟙_ C) ◁ ε[H] ≫ (ρ_ (𝟙_ C)).hom
  δ := r.split
  δ_natural_left {X Y} f Z := by
    have w := r.naturality f (𝟙 Z)
    rw [id_whiskerRight,tensorHom_id,tensorHom_id] at w
    exact w.symm
  δ_natural_right {X Y} Z f := by
    have w := r.naturality (𝟙 Z) f
    rw [id_whiskerRight,id_tensorHom,id_tensorHom] at w
    exact w.symm
  oplax_associativity := r.associative
  oplax_left_unitality := r.left_unit
  oplax_right_unitality := r.right_unit

end Central
end CatLib.CentralHopf
