/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:58:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorSymmetrizer
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Commuting parametrized operators

An operator `a : W ⊗ X ⟶ W` is a family of endomorphisms parametrized by
`X`. Products use tensor products of parameters. Commuting means that the
two products agree after swapping those parameters. This is the elementwise
calculus of a commutative subalgebra of the internal endomorphism object,
without a closedness assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {W X Y Z X' Y' : C}

/-- First apply `a`, then `b`, with parameters grouped into `X ⊗ Y`. -/
def operatorProduct (a : W ⊗ X ⟶ W) (b : W ⊗ Y ⟶ W) : W ⊗ (X ⊗ Y) ⟶ W :=
  (α_ W X Y).inv ≫ a ▷ Y ≫ b

/-- Evaluate the family at a global element `x : 𝟙 ⟶ X`. -/
def operatorValue (a : W ⊗ X ⟶ W) (x : 𝟙_ C ⟶ X) : W ⟶ W :=
  (ρ_ W).inv ≫ W ◁ x ≫ a

@[reassoc] theorem operatorProduct_assoc (a : W ⊗ X ⟶ W) (b : W ⊗ Y ⟶ W) (c : W ⊗ Z ⟶ W) :
    operatorProduct (operatorProduct a b) c =
      W ◁ (α_ X Y Z).hom ≫ operatorProduct a (operatorProduct b c) := by
  unfold operatorProduct
  monoidal

@[reassoc] theorem operatorProduct_natural (a : W ⊗ X ⟶ W) (b : W ⊗ Y ⟶ W)
    (f : X' ⟶ X) (g : Y' ⟶ Y) :
    operatorProduct (W ◁ f ≫ a) (W ◁ g ≫ b) =
      W ◁ (f ⊗ₘ g) ≫ operatorProduct a b := by
  rw [tensorHom_def, operatorProduct, operatorProduct, comp_whiskerRight, Category.assoc,
    ← whisker_exchange_assoc, whiskerLeft_comp]
  monoidal

@[reassoc] theorem operatorProduct_unit_left (a : W ⊗ X ⟶ W) :
    operatorProduct (ρ_ W).hom a = W ◁ (λ_ X).hom ≫ a := by
  unfold operatorProduct
  monoidal

@[reassoc] theorem operatorProduct_unit_right (a : W ⊗ X ⟶ W) :
    operatorProduct a (ρ_ W).hom = W ◁ (ρ_ X).hom ≫ a := by
  unfold operatorProduct
  monoidal

theorem operatorValue_product (a : W ⊗ X ⟶ W) (b : W ⊗ Y ⟶ W)
    (x : 𝟙_ C ⟶ X) (y : 𝟙_ C ⟶ Y) :
    operatorValue (operatorProduct a b) ((λ_ _).inv ≫ (x ⊗ₘ y)) =
      operatorValue a x ≫ operatorValue b y := by
  rw [operatorValue, tensorHom_def, operatorProduct]
  unfold operatorValue
  rw [Category.assoc, Category.assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc a y]
  monoidal

variable [SymmetricCategory C]

/-- The equality `a(x)b(y) = b(y)a(x)` on the whole parameter object. -/
def OperatorsCommute (a : W ⊗ X ⟶ W) (b : W ⊗ Y ⟶ W) : Prop :=
  operatorProduct a b = W ◁ (β_ X Y).hom ≫ operatorProduct b a

theorem operatorsCommute_self_iff (a : W ⊗ X ⟶ W) :
    OperatorsCommute a a ↔ rightSwap X W ≫ a ▷ X ≫ a = a ▷ X ≫ a := by
  unfold OperatorsCommute operatorProduct rightSwap
  rw [← cancel_epi (α_ W X X).hom, Iso.hom_inv_id_assoc, eq_comm]
  simp only [Category.assoc]

namespace OperatorsCommute
variable {a : W ⊗ X ⟶ W} {b : W ⊗ Y ⟶ W} {c : W ⊗ Z ⟶ W}

theorem symm (h : OperatorsCommute a b) : OperatorsCommute b a := by
  unfold OperatorsCommute at *
  rw [h, ← Category.assoc, ← whiskerLeft_comp, SymmetricCategory.symmetry,
    whiskerLeft_id, Category.id_comp]

theorem natural (h : OperatorsCommute a b) (f : X' ⟶ X) (g : Y' ⟶ Y) :
    OperatorsCommute (W ◁ f ≫ a) (W ◁ g ≫ b) := by
  unfold OperatorsCommute at *
  rw [operatorProduct_natural, operatorProduct_natural, h,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, braiding_naturality]

theorem unit (a : W ⊗ X ⟶ W) : OperatorsCommute a (ρ_ W).hom := by
  rw [OperatorsCommute, operatorProduct_unit_left, operatorProduct_unit_right,
    braiding_tensorUnit_right]
  simp

theorem product_left (h : OperatorsCommute a c) (j : OperatorsCommute b c) :
    OperatorsCommute (operatorProduct a b) c := by
  have nl {X Y Z : C} (f : X ⟶ Y) (v : W ⊗ Y ⟶ W) (w : W ⊗ Z ⟶ W) :
      operatorProduct (W ◁ f ≫ v) w = W ◁ (f ▷ Z) ≫ operatorProduct v w := by
    simpa using operatorProduct_natural v w f (𝟙 Z)
  have nr {X Y Z : C} (f : X ⟶ Y) (v : W ⊗ Y ⟶ W) (w : W ⊗ Z ⟶ W) :
      operatorProduct w (W ◁ f ≫ v) = W ◁ (Z ◁ f) ≫ operatorProduct w v := by
    simpa using operatorProduct_natural w v (𝟙 Z) f
  have re : operatorProduct a (operatorProduct c b) =
      W ◁ (α_ X Z Y).inv ≫ operatorProduct (operatorProduct a c) b := by
    rw [operatorProduct_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
  unfold OperatorsCommute at *
  rw [operatorProduct_assoc, j, nr, re, h, nl, operatorProduct_assoc, braiding_tensor_left_hom]
  simp only [whiskerLeft_comp, Category.assoc]

end OperatorsCommute
end CatLib
