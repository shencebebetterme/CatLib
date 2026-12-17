/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:14:01 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Products of free columns over a braided commutative algebra

The two identities of Lemma 2.1 of Hexagon 2612.01644v2 are identities
of morphisms. Only the algebra object is required to be commutative.
The ambient braiding need not be symmetric.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FreeColumn
open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {A U V W : C} [MonObj A]

/-- Free right-module extension of a family of columns. -/
def extend (g : V ⟶ U ⊗ A) : V ⊗ A ⟶ U ⊗ A :=
  g ▷ A ≫ (α_ U A A).hom ≫ U ◁ μ[A]

theorem extend_comp (g : V ⟶ U ⊗ A) (t : U ⟶ W) :
    extend g ≫ t ▷ A = extend (g ≫ t ▷ A) := by
  rw [extend, extend, Category.assoc, Category.assoc, whisker_exchange,
    comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]

/-- Insert one column immediately after `V`. -/
def insert (u : 𝟙_ C ⟶ U ⊗ A) (V : C) : V ⟶ (V ⊗ U) ⊗ A :=
  (ρ_ V).inv ≫ V ◁ u ≫ (α_ V U A).inv

/-- The product read on the unit, with the second column inserted
between the two output factors of the first column. -/
def star (v : 𝟙_ C ⟶ V ⊗ A) (u : 𝟙_ C ⟶ U ⊗ A) :
    𝟙_ C ⟶ (V ⊗ U) ⊗ A :=
  v ≫ extend (insert u V)

theorem star_eq (v : 𝟙_ C ⟶ V ⊗ A) (u : 𝟙_ C ⟶ U ⊗ A) :
    star v u = v ≫ V ◁ ((λ_ A).inv ≫ extend u) ≫ (α_ V U A).inv := by
  unfold star extend insert
  monoidal

variable [BraidedCategory C]

omit [MonObj A] in
/-- Naturality at `u` and the hexagon, with the final positive crossing cancelled. -/
theorem insert_braiding_inv (u : 𝟙_ C ⟶ U ⊗ A) (V : C) :
    insert u V ≫ (β_ U V).inv ▷ A =
      (λ_ V).inv ≫ u ▷ V ≫ (α_ U A V).hom ≫ U ◁ (β_ A V).hom ≫ (α_ U V A).inv := by
  have h := braiding_naturality_left u V
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  rw [insert, Category.assoc, Category.assoc]
  rw [← Iso.inv_hom_id_assoc (λ_ V) ((ρ_ V).inv ≫ V ◁ u ≫
    (α_ V U A).inv ≫ (β_ U V).inv ▷ A)]
  rw [← Category.assoc (λ_ V).hom, ← Category.assoc _ (V ◁ u), ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- Left action of `A` on a column through the braiding. -/
def leftInsert (u : 𝟙_ C ⟶ U ⊗ A) : A ⟶ U ⊗ A :=
  (ρ_ A).inv ≫ A ◁ u ≫ (α_ A U A).inv ≫
    (β_ A U).hom ▷ A ≫ (α_ U A A).hom ≫ U ◁ μ[A]

variable [IsCommMonObj A]

theorem leftInsert_eq (u : 𝟙_ C ⟶ U ⊗ A) :
    leftInsert u = (λ_ A).inv ≫ extend u := by
  have h := braiding_naturality_right A u
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  have h' := congrArg (fun g => (ρ_ A).inv ≫ g ≫ (α_ U A A).hom ≫ U ◁ μ[A]) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp,
    IsCommMonObj.mul_comm] at h'
  exact h'

/-- The braided free-product comparison, evaluated on two columns. -/
theorem star_eq_left (v : 𝟙_ C ⟶ V ⊗ A) (u : 𝟙_ C ⟶ U ⊗ A) :
    star v u = v ≫ V ◁ leftInsert u ≫ (α_ V U A).inv := by
  rw [star_eq, leftInsert_eq]

/-- A negative crossing swaps the two column indices. -/
theorem star_braiding_inv (v : 𝟙_ C ⟶ V ⊗ A) (u : 𝟙_ C ⟶ U ⊗ A) :
    star v u ≫ (β_ U V).inv ▷ A = star u v := by
  rw [star, Category.assoc, extend_comp, insert_braiding_inv, star_eq_left]
  unfold extend leftInsert
  calc
    _ = v ≫ (λ_ (V ⊗ A)).inv ≫ u ▷ (V ⊗ A) ≫ (α_ U A (V ⊗ A)).hom ≫
        U ◁ ((α_ A V A).inv ≫ (β_ A V).hom ▷ A ≫ (α_ V A A).hom ≫ V ◁ μ[A]) ≫
        (α_ U V A).inv := by monoidal
    _ = _ := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, unitors_inv_equal,
        ← rightUnitor_inv_naturality_assoc]
      monoidal

end CatLib.Frobenius.FreeColumn
