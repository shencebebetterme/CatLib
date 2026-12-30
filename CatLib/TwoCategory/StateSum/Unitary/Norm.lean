/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:15 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Basic
public import CatLib.CategoryTheory.Dagger.FunctorNorm

/-! # Norm estimates for pasting diagrams in C*-bicategories

A linear dagger functor between C*-categories induces star algebra
homomorphisms on all endomorphism algebras. Contractivity follows
first on endomorphisms and then on arbitrary arrows, by the C*-identity.
In particular whiskering is contractive without a separate axiom.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Bicategory

namespace TwoCategory.CStarBicategory
open CStarCategory
variable {B : Type*} [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)]
  [∀ X Y : B, Linear ℂ (X ⟶ Y)] [∀ X Y : B, CStarCategory (X ⟶ Y)]
  [CStarBicategory B] {X Y Z : B} {f g : X ⟶ Y} {p q : Y ⟶ Z}

theorem norm_left_le (f : X ⟶ Y) (v : p ⟶ q) :
    norm (f ◁ v) ≤ norm v :=
  norm_map_le (Bicategory.precomp Z f) (fun u => (DaggerBicategory.left f u).symm) v

theorem norm_right_le (u : f ⟶ g) (p : Y ⟶ Z) :
    norm (u ▷ p) ≤ norm u :=
  norm_map_le (Bicategory.postcomp X p) (fun v => (DaggerBicategory.right v p).symm) u

/-- Tensoring two neighbouring boxes has norm at most the product of their norms. -/
theorem norm_horizontal_le (u : f ⟶ g) (v : p ⟶ q) :
    norm (horizontal u v) ≤ norm u * norm v :=
  (norm_comp_le (u ▷ p) (g ◁ v)).trans
    (mul_le_mul (norm_right_le u p) (norm_left_le g v) (norm_nonneg _) (norm_nonneg _))

/-- The diagram obtained by gluing a row to its reflection vanishes
exactly when the original row vanishes. -/
theorem horizontal_double_zero (u : f ⟶ g) (v : p ⟶ q) :
    horizontal (u ≫ dagger u) (v ≫ dagger v) = 0 ↔ horizontal u v = 0 := by
  rw [← horizontal_comp,← DaggerBicategory.horizontal_dagger,comp_dagger_eq_zero_iff]

/-- Norm of the double of a horizontal row. -/
theorem horizontal_double_norm (u : f ⟶ g) (v : p ⟶ q) :
    norm (horizontal (u ≫ dagger u) (v ≫ dagger v)) = norm (horizontal u v) ^ 2 := by
  rw [← horizontal_comp,← DaggerBicategory.horizontal_dagger]
  exact norm_comp_dagger _

end TwoCategory.CStarBicategory
end CatLib
