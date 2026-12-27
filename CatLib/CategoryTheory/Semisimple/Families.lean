/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.CategoryTheory.Semisimple.Projective
public import CatLib.CategoryTheory.Semisimple.Schur
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

@[expose] public section
open CatLib
/-!
# Semisimple abelian categories

In a semisimple abelian category every monomorphism and every epimorphism splits, every simple
object that maps nontrivially to an object is a direct summand of it, and nonzero morphisms are
detected by simple summands.
-/

universe v u

namespace CatLib.HasSimpleBiproducts

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C]

variable [Abelian C] [HasSimpleBiproducts C]

/-- A monomorphism out of a simple object splits. -/
theorem exists_retraction_of_simple {S Y : C} [Simple S] (i : S ⟶ Y) [Mono i] :
    ∃ r : Y ⟶ S, i ≫ r = 𝟙 S := by
  have hi : i ≠ 0 := fun h => id_nonzero S (by rw [← cancel_mono i, h]; simp)
  have := HasSchurDecomposition.ofAbelian (C := C)
    (fun X => (hasSimpleBiproduct_iff X).mp (decompose X))
  exact HasSchurDecomposition.exists_retraction_of_simple hi

/-- Every object of a semisimple abelian category is injective. -/
theorem injective (X : C) : Injective X where
  factors {A B} g f _ := by
    obtain ⟨n, T, p, s, hT, hsp, htot⟩ :=
      (HasSimpleBiproducts.decompose X).exists_total
    have key : ∀ i, ∃ h : B ⟶ T i, f ≫ h = g ≫ p i := fun i => by
      have := hT i
      obtain ⟨r, hr⟩ := exists_retraction_of_simple (pushout.inr f (g ≫ p i))
      exact ⟨pushout.inl f (g ≫ p i) ≫ r, by rw [pushout.condition_assoc, hr, Category.comp_id]⟩
    choose h hh using key
    refine ⟨∑ i, h i ≫ s i, ?_⟩
    simp only [Preadditive.comp_sum, reassoc_of% hh]
    rw [← Preadditive.comp_sum, htot, Category.comp_id]

/-- A subobject in a semisimple abelian category is a direct summand. -/
theorem exists_retract_of_mono {X Y : C} (i : X ⟶ Y) [Mono i] :
    ∃ r : Retract X Y, r.i = i :=
  have := injective X
  ⟨⟨i, Injective.factorThru (𝟙 X) i, Injective.comp_factorThru _ _⟩, rfl⟩

/-- A quotient object in a semisimple abelian category is a direct summand. -/
theorem exists_retract_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] :
    ∃ r : Retract Y X, r.r = p :=
  have := HasSimpleBiproducts.projective Y
  ⟨⟨Projective.factorThru (𝟙 Y) p, p, Projective.factorThru_comp _ _⟩, rfl⟩

end CatLib.HasSimpleBiproducts
