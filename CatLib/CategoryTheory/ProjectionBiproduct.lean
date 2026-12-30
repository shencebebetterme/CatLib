/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:21:05 +08:00
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Biproducts from finite families of projections -/

@[expose] public section
namespace CatLib
open CategoryTheory Limits Idempotents
open scoped Classical

/-- Orthogonal idempotents have disjoint summands. The map from the
biproduct of prescribed splittings is split mono, even if the sum of
the idempotents is a proper projection. -/
theorem biproduct_desc_lift_of_orthogonal {C I : Type*} [Category* C] [Preadditive C]
    {X : C} {V : I → C} [HasBiproduct V] (a : ∀ i, V i ⟶ X) (b : ∀ i, X ⟶ V i)
    (ab : ∀ i, a i ≫ b i = 𝟙 _) (off : ∀ i j, i ≠ j → (b i ≫ a i) ≫ b j ≫ a j = 0) :
    biproduct.desc a ≫ biproduct.lift b = 𝟙 _ := by
  have orth (i j : I) (ne : i ≠ j) : a i ≫ b j = 0 := by
    simpa [ab, Category.assoc, ← Category.assoc (a i) (b i), ← Category.assoc (a j) (b j)]
      using congrArg (fun f => a i ≫ f ≫ b j) (off i j ne)
  apply biproduct.hom_ext
  intro j
  apply biproduct.hom_ext'
  intro i
  by_cases h : i = j
  · subst j
    simp [ab]
  · simp [orth i j h, biproduct.ι_π_ne _ h]

/-- In an idempotent complete additive category, a finite family of
pairwise orthogonal projections summing to the identity is realized by a
biproduct. The isomorphism realizes each prescribed matrix coefficient. -/
theorem exists_biproduct_of_projections {C I : Type*} [Category* C] [Preadditive C]
    [IsIdempotentComplete C] [HasFiniteBiproducts C] [Fintype I]
    {X : C} (p : I → (X ⟶ X)) (idem : ∀ i, p i ≫ p i = p i)
    (off : ∀ i j, i ≠ j → p i ≫ p j = 0) (total : ∑ i, p i = 𝟙 X) :
    ∃ (V : I → C) (e : X ≅ ⨁ V), ∀ i,
      e.hom ≫ biproduct.π V i ≫ biproduct.ι V i ≫ e.inv = p i := by
  choose V a b ab ba using fun i => IsIdempotentComplete.idempotents_split X _ (idem i)
  let e : X ≅ ⨁ V := {
    hom := biproduct.lift b
    inv := biproduct.desc a
    hom_inv_id := by rw [biproduct.lift_desc]; simp only [ba, total]
    inv_hom_id := biproduct_desc_lift_of_orthogonal a b ab (fun i j ne => by
      rw [ba, ba, off i j ne]) }
  exact ⟨V, e, fun i => by simp [e, ba]⟩

end CatLib
