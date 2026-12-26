/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.Centralizer
public import Canon.TensorCat.Functor
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section
/-! # Centralizers and braided functors -/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]

/-- A braided monoidal functor carries the double braiding of `X` and `Y` to the double
braiding of `F X` and `F Y`, conjugated by the tensorator of `F`. -/
theorem map_doubleBraiding (F : B ⥤ M) [F.Braided] (X Y : B) :
    F.map ((β_ X Y).hom ≫ (β_ Y X).hom) =
      δ F X Y ≫ ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫ μ F X Y := by
  simp only [Category.assoc, Functor.map_comp]
  rw [← Functor.LaxBraided.braided, ← Functor.LaxBraided.braided_assoc,
    Functor.Monoidal.δ_μ_assoc]

section Preadditive

variable [Preadditive B] [Preadditive M]

end Preadditive

section Lift

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]

end Lift

section DoubleBraidingScalar

variable {R : Type*} [Semiring R] [Preadditive B] [Linear R B] [Preadditive M] [Linear R M]

/-- A linear braided monoidal functor preserves the scalar by which a double braiding
acts. -/
theorem doubleBraiding_map_eq_smul (F : B ⥤ M) [F.Braided] [F.Additive] [F.Linear R]
    {X Y : B} {c : R} (h : (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y)) :
    (β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom =
      c • 𝟙 (F.obj X ⊗ F.obj Y) := by
  have h1 := map_doubleBraiding F X Y
  rw [h, F.map_smul, F.map_id] at h1
  have h2 : μ F X Y ≫ (c • 𝟙 (F.obj (X ⊗ Y))) ≫ δ F X Y =
      μ F X Y ≫ (δ F X Y ≫ ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫
        μ F X Y) ≫ δ F X Y := by rw [h1]
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.Monoidal.μ_δ_assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h2
  exact h2.symm

end DoubleBraidingScalar

end TensorCat
