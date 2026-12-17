/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:59:22 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger
public import Mathlib.Tactic.Linarith

/-! # Norms of adjoints and unitary changes of objects

The C*-identity and the composition bound imply adjoint isometry
(TauCeti, `Analysis.CStarAlgebra.Category.Basic`, f98bd9c3).
All norms are those chosen by CatLib's C*-structure.
-/

@[expose] public section
open CategoryTheory

namespace CatLib.CStarCategory

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z : C}

theorem norm_nonneg (f : X ⟶ Y) : 0 ≤ norm f :=
  letI := homNorm X Y
  (normCore X Y).norm_nonneg f

@[simp] theorem norm_eq_zero_iff (f : X ⟶ Y) : norm f = 0 ↔ f = 0 :=
  letI := homNorm X Y
  (normCore X Y).norm_eq_zero_iff f

/-- The adjoint preserves the Banach norm of a morphism. -/
@[simp] theorem norm_dagger (f : X ⟶ Y) : norm (dagger f) = norm f := by
  have le {V W : C} (g : V ⟶ W) : norm g ≤ norm (dagger g) := by
    have h := norm_comp_le g (dagger g)
    rw [norm_comp_dagger] at h
    change norm g ^ 2 ≤ norm g * norm (dagger g) at h
    by_cases hz : norm g = 0
    · simpa only [hz] using norm_nonneg (dagger g)
    · exact le_of_mul_le_mul_left (by simpa only [pow_two] using h)
        (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hz))
  exact le_antisymm (by simpa using le (dagger f)) (le f)

/-- A morphism vanishes if its product with its adjoint vanishes. -/
@[simp] theorem comp_dagger_eq_zero_iff (f : X ⟶ Y) : f ≫ dagger f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply (norm_eq_zero_iff f).mp
    apply sq_eq_zero_iff.mp
    rw [← norm_comp_dagger, h]
    exact (norm_eq_zero_iff _).mpr rfl
  · rintro rfl
    simp

/-- The C*-identity for the endomorphism of the target. -/
theorem norm_dagger_comp (f : X ⟶ Y) : norm (dagger f ≫ f) = norm f ^ 2 := by
  simpa using norm_comp_dagger (dagger f)

@[simp] theorem dagger_comp_eq_zero_iff (f : X ⟶ Y) : dagger f ≫ f = 0 ↔ f = 0 := by
  calc
    _ ↔ dagger f = 0 := by simpa using comp_dagger_eq_zero_iff (dagger f)
    _ ↔ f = 0 := by rw [← norm_eq_zero_iff, norm_dagger, norm_eq_zero_iff]

/-- Postcomposition with a unitary isomorphism preserves the morphism norm. -/
theorem norm_comp_unitary (f : X ⟶ Y) (e : Y ≅ Z) (he : IsUnitaryIso e) :
    norm (f ≫ e.hom) = norm f := by
  have square := norm_comp_dagger (f ≫ e.hom)
  rw [DaggerCategory.dagger_comp, he, Category.assoc, e.hom_inv_id_assoc,
    norm_comp_dagger] at square
  nlinarith [norm_nonneg f, norm_nonneg (f ≫ e.hom)]

/-- Precomposition with a unitary isomorphism preserves the morphism norm. -/
theorem norm_unitary_comp (e : X ≅ Y) (he : IsUnitaryIso e) (f : Y ⟶ Z) :
    norm (e.hom ≫ f) = norm f := by
  rw [← norm_dagger (e.hom ≫ f), DaggerCategory.dagger_comp, he]
  exact (norm_comp_unitary (dagger f) e.symm he.symm).trans (norm_dagger f)

end CatLib.CStarCategory
