/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:03:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SymmetricOperators
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Duality for parametrized endomorphisms

The tensor–Hom adjunction takes an action `W ⊗ D ⟶ W` to a coaction
`W ⟶ W ⊗ X` for an exact pairing of `D` with `X`. Crossing another
parameter `Y` past this pair converts commutativity into an intertwining
identity. In particular a symmetric iterated coaction gives a commuting
family of operators parametrized by the dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorDuality
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {W X Y Z D : C}

/-- The symmetry of the last two factors, retaining the initial object `W`. -/
def swap (W X Y : C) : (W ⊗ X) ⊗ Y ⟶ (W ⊗ Y) ⊗ X :=
  (α_ W X Y).hom ≫ W ◁ (β_ X Y).hom ≫ (α_ W Y X).inv

@[reassoc] theorem swap_cancel (W X Y : C) : swap W X Y ≫ swap W Y X = 𝟙 _ := by
  simp only [swap, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

@[reassoc] theorem swap_naturality {V : C} (f : W ⟶ V) (X Y : C) :
    f ▷ X ▷ Y ≫ swap V X Y = swap W X Y ≫ f ▷ Y ▷ X := by
  rw [swap, swap, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]
  simp only [Category.assoc]

@[reassoc] theorem swap_right {V : C} (f : W ⟶ V) (U X : C) :
    (U ⊗ X) ◁ f ≫ swap U X V = swap U X W ≫ (U ◁ f) ▷ X := by
  simp only [swap, Category.assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, braiding_naturality_right, whiskerLeft_comp,
    associator_inv_naturality_middle]

/-- Moving a parameter through two consecutive slots. -/
@[reassoc] theorem swap_tensor_right (W X Y Z : C) :
    (α_ (W ⊗ X) Y Z).hom ≫ swap W X (Y ⊗ Z) =
      swap W X Y ▷ Z ≫ swap (W ⊗ Y) X Z ≫ (α_ W Y Z).hom ▷ X := by
  unfold swap
  rw [braiding_tensor_right_hom]
  monoidal

/-- Inserting a pair and crossing the first output past `Y` is equivalent
to inserting it before `Y` and crossing only the second output. -/
@[reassoc] theorem insert_swap (W Y : C) (v : 𝟙_ C ⟶ D ⊗ X) :
    ((ρ_ (W ⊗ Y)).inv ≫ (W ⊗ Y) ◁ v ≫ (α_ (W ⊗ Y) D X).inv) ≫ swap W Y D ▷ X =
      ((ρ_ W).inv ≫ W ◁ v ≫ (α_ W D X).inv) ▷ Y ≫ swap (W ⊗ D) X Y := by
  have aux : (ρ_ (W ⊗ Y)).inv ≫ (W ⊗ Y) ◁ v ≫ swap W Y (D ⊗ X) =
      ((ρ_ W).inv ≫ W ◁ v) ▷ Y := by
    rw [swap_right, swap, braiding_tensorUnit_right]
    monoidal
  have e := congrArg (fun f => f ≫ (α_ W D X).inv ▷ Y ≫ swap (W ⊗ D) X Y) aux
  have s := congrArg (fun f => (α_ (W ⊗ Y) D X).inv ≫ f) (swap_tensor_right W Y D X)
  simp only [Iso.inv_hom_id_assoc] at s
  rw [s] at e
  simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, swap_cancel, Category.comp_id] at e
  simpa only [comp_whiskerRight, Category.assoc] using e

section Mate
variable [ExactPairing D X]

/-- Sliding `Y` around the conjugate pair converts its crossing with `D`
to a crossing with `X` under the adjunction. -/
theorem curry_swap (b : W ⊗ D ⟶ W) (Y : C) :
    tensorRightHomEquiv (W ⊗ Y) D X (W ⊗ Y) (swap W Y D ≫ b ▷ Y) =
      (tensorRightHomEquiv W D X W b) ▷ Y ≫ swap W X Y := by
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  simp only [comp_whiskerRight, Category.assoc]
  have h := insert_swap_assoc W Y (η_ D X) (b ▷ Y ▷ X)
  simp only [comp_whiskerRight, Category.assoc] at h
  rw [h, swap_naturality]

omit [SymmetricCategory C] in
/-- Precomposition by a map on the untouched variable is natural for currying. -/
theorem curry_natural {V U : C} (g : V ⟶ W) (f : W ⊗ D ⟶ U) :
    tensorRightHomEquiv V D X U (g ▷ D ≫ f) = g ≫ tensorRightHomEquiv W D X U f := by
  apply (tensorRightHomEquiv V D X U).symm.injective
  rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]

/-- Commutativity with the transposed family is detected by the coaction. -/
theorem commute_of_coaction (a : W ⊗ Y ⟶ W) (b : W ⊗ D ⟶ W) (c : W ⟶ W ⊗ X)
    (hc : tensorRightHomEquiv W D X W b = c)
    (h : a ≫ c = c ▷ Y ≫ swap W X Y ≫ a ▷ X) : OperatorsCommute a b := by
  unfold OperatorsCommute operatorProduct
  apply (cancel_epi (α_ W Y D).hom).mp
  rw [Iso.hom_inv_id_assoc]
  suffices e : a ▷ D ≫ b = (swap W Y D ≫ b ▷ Y) ≫ a by
    simpa only [swap, Category.assoc] using e
  apply (tensorRightHomEquiv (W ⊗ Y) D X W).injective
  rw [curry_natural, tensorRightHomEquiv_naturality, curry_swap, hc, Category.assoc, h]

/-- Symmetry of the iterated coaction makes its transpose commute with itself. -/
theorem commute_self_of_coaction (b : W ⊗ D ⟶ W) (c : W ⟶ W ⊗ X)
    (hc : tensorRightHomEquiv W D X W b = c)
    (h : c ≫ c ▷ X ≫ rightSwap X W = c ≫ c ▷ X) : OperatorsCommute b b := by
  apply commute_of_coaction b b c hc
  apply (tensorRightHomEquiv W D X (W ⊗ X)).injective
  rw [tensorRightHomEquiv_naturality, curry_natural, curry_swap, hc]
  exact h.symm

end Mate

/-- Contracting a commuting pair against the cup amounts to applying
the operator after the coaction transposed from its partner. -/
theorem value_cup [ExactPairing X D] (a : W ⊗ X ⟶ W) (b : W ⊗ D ⟶ W)
    (comm : OperatorsCommute a b) :
    operatorValue (operatorProduct a b) (η_ X D) =
      (letI := exactPairing_swap X D
       tensorRightHomEquiv W D X W b) ≫ a := by
  rw [operatorValue, comm, ← whiskerLeft_comp_assoc]
  have e : (β_ X D).hom = (β_ D X).inv := by
    rw [← cancel_mono (β_ D X).hom, SymmetricCategory.symmetry, Iso.inv_hom_id]
  rw [e]
  let := exactPairing_swap X D
  change _ ≫ W ◁ η_ D X ≫ operatorProduct b a =
    ((ρ_ W).inv ≫ W ◁ η_ D X ≫ (α_ W D X).inv ≫ b ▷ X) ≫ a
  simp only [operatorProduct, Category.assoc]

end CatLib.OperatorDuality
