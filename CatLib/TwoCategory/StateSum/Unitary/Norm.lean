/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:15 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Basic
public import CatLib.CategoryTheory.CStarEnd
public import Mathlib.Analysis.CStarAlgebra.Hom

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

namespace CStarCategory
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear ℂ C] [Linear ℂ D] [CStarCategory C] [CStarCategory D]
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
    (h : ∀ {X Y : C} (v : X ⟶ Y), F.map (dagger v) = dagger (F.map v))

theorem double_norm {X Y : C} (u : X ⟶ Y) :
    norm (u ≫ dagger u) = norm u ^ 2 := norm_comp_dagger u

attribute [local instance] endAlgebra

/-- A linear dagger functor gives a star homomorphism on endomorphisms.
Multiplication in both endomorphism rings is reverse composition. -/
def mapEndStar (h : ∀ {X Y : C} (v : X ⟶ Y), F.map (dagger v) = dagger (F.map v))
    (X : C) : End X →⋆ₙₐ[ℂ] End (F.obj X) where
  toFun a := ⟨F.map a.asHom⟩
  map_zero' := End.ext (F.map_zero X X)
  map_add' a b := End.ext (by exact F.map_add)
  map_mul' a b := End.ext (F.map_comp b.asHom a.asHom)
  map_smul' c a := End.ext (by exact F.map_smul (R := ℂ) c _)
  map_star' a := End.ext (h a.asHom)

include h in
/-- The local operator norm is nonincreasing under complex-linear dagger functors. -/
theorem norm_map_le {X Y : C} (u : X ⟶ Y) : norm (F.map u) ≤ norm u := by
  have le : norm (F.map (u ≫ dagger u)) ≤ norm (u ≫ dagger u) :=
    NonUnitalStarAlgHom.norm_apply_le (mapEndStar F h X) ⟨u ≫ dagger u⟩
  rw [F.map_comp,h,double_norm,double_norm] at le
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp le

include h in
/-- A faithful linear dagger functor preserves every morphism norm. -/
theorem norm_map_eq [F.Faithful] {X Y : C} (u : X ⟶ Y) : norm (F.map u) = norm u := by
  have inj : Function.Injective (mapEndStar F h X) := by
    intro a b e
    exact End.ext (F.map_injective (congrArg End.asHom e))
  have eq : norm (F.map (u ≫ dagger u)) = norm (u ≫ dagger u) :=
    NonUnitalStarAlgHom.norm_map (mapEndStar F h X) inj ⟨u ≫ dagger u⟩
  rw [F.map_comp,h,double_norm,double_norm] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

end CStarCategory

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
  rw [← horizontal_comp,← DaggerBicategory.horizontal_dagger,double_norm]

end TwoCategory.CStarBicategory
end CatLib
