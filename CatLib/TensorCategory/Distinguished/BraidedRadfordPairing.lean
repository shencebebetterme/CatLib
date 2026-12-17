/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:46:45 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordNaturality
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Computing the Radford crossing in a braided category

Moving a projective test object through a crossing compares the two
transposes defining the Radford map. The braid hexagon and naturality
of the perfect pairing suffice; semisimplicity plays no role.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford.Pairing
open CategoryTheory MonoidalCategory BraidedCategory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Moving the left dual L through the test object turns a right transpose
back into a left transpose when the two caps are identified by the crossing. -/
theorem transpose_braiding {U L R V P D : C} [ExactPairing U L] [ExactPairing R V]
    (b : L ⟶ R) (v : U ⟶ V) (cap : (β_ L U).hom ≫ (v ⊗ₘ b) ≫ ε_ R V = ε_ U L)
    (g : P ⟶ U ⊗ D) :
    (β_ L P).hom ≫ P ◁ b ≫ (tensorRightHomEquiv P R V D).symm
      (g ≫ (β_ U D).hom ≫ D ◁ v) = (tensorLeftHomEquiv P U L D).symm g := by
  let s := (v ⊗ₘ b) ≫ ε_ R V
  change _ = L ◁ g ≫ (α_ _ _ _).inv ≫ ε_ U L ▷ D ≫ (λ_ D).hom
  calc
    _ = (β_ L P).hom ≫ g ▷ L ≫ (β_ U D).hom ▷ L ≫ (α_ _ _ _).hom ≫ D ◁ s ≫ (ρ_ D).hom := by
      change (β_ L P).hom ≫ P ◁ b ≫ (g ≫ (β_ U D).hom ≫ D ◁ v) ▷ R ≫
        (α_ _ _ _).hom ≫ D ◁ ε_ R V ≫ (ρ_ D).hom = _
      simp only [comp_whiskerRight, Category.assoc]
      rw [whisker_exchange_assoc g b, whisker_exchange_assoc (β_ U D).hom b]
      simp only [s, tensorHom_def', whiskerLeft_comp, Category.assoc]
      monoidal
    _ = L ◁ g ≫ (α_ _ _ _).inv ≫ (β_ L U).hom ▷ D ≫ (β_ (U ⊗ L) D).hom ≫ D ◁ s ≫ (ρ_ D).hom := by
      rw [← braiding_naturality_right_assoc, braiding_tensor_right_hom, braiding_tensor_left_hom]
      monoidal
    _ = _ := by
      rw [← braiding_naturality_left_assoc, braiding_tensorUnit_left, ← comp_whiskerRight_assoc, cap]
      simp

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  [BraidedCategory C] {D : C} (t : Pairing k D)

/-- A projective-perfect pairing detects the twisted crossing on any
compatible choices of a left dual pair and a right dual pair. -/
theorem crossing_of_braiding (X L R U V : C) [ExactPairing L X] [ExactPairing X R]
    [ExactPairing U L] [ExactPairing R V] (b : L ⟶ R) (v : U ⟶ V)
    (cup : η_ L X ≫ (β_ L X).hom ≫ X ◁ b = η_ X R)
    (cap : (β_ L U).hom ≫ (v ⊗ₘ b) ≫ ε_ R V = ε_ U L) :
    (t.crossing X L R U V).hom = (β_ U D).hom ≫ D ◁ v := by
  let P := Projective.over (U ⊗ D)
  let g : P ⟶ U ⊗ D := Projective.π _
  let := projective_tensor_left L P
  let := projective_tensor_right P R
  apply (cancel_epi g).mp
  apply (t.rightForm X R V P).injective
  ext a
  rw [crossing_eq, leftForm_apply, rightForm_apply, ← transpose_braiding b v cap,
    ← Category.assoc (β_ L P).hom, t.natural, Category.assoc, braiding_naturality_right_assoc,
    ← whisker_exchange a b, ← Category.assoc (β_ L X).hom, ← Category.assoc (η_ L X), cup]

end CatLib.Radford.Pairing
