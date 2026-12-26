/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:22:53 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger

/-! # Conjugate-linear adjoints

Linearity is a property of the specified adjoints. In particular, it makes sense
before a choice of complete norms on morphism spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

/-- A contravariant involution that fixes objects preserves identities automatically. -/
@[instance_reducible] def DaggerCategory.ofInvolution {C : Type*} [Category* C]
    (d : ∀ ⦃X Y : C⦄, (X ⟶ Y) → (Y ⟶ X))
    (comp : ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), d (f ≫ g) = d g ≫ d f)
    (invol : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), d (d f) = f) : DaggerCategory C where
  dagger := fun f => d f
  dagger_id X := by
    have h := comp (d (𝟙 X)) (𝟙 X)
    rw [Category.comp_id, invol, Category.comp_id] at h
    exact h.symm
  dagger_comp := fun f g => comp f g
  dagger_dagger := fun f => invol f

/-- The dagger is conjugate-linear on each morphism space. -/
class DaggerLinear (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] :
    Prop where
  add {X Y : C} (f g : X ⟶ Y) : dagger (f + g) = dagger f + dagger g
  smul {X Y : C} (z : ℂ) (f : X ⟶ Y) : dagger (z • f) = star z • dagger f

instance (priority := low) {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [CStarCategory C] : DaggerLinear C :=
  ⟨CStarCategory.dagger_add,CStarCategory.dagger_smul⟩

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerLinear C]

/-- The conjugate-linear map on a fixed morphism space. -/
def daggerMap (X Y : C) : (X ⟶ Y) →ₗ⋆[ℂ] (Y ⟶ X) where
  toFun := dagger
  map_add' := DaggerLinear.add
  map_smul' := DaggerLinear.smul

variable {X Y : C}

@[simp] theorem daggerMap_apply (f : X ⟶ Y) : daggerMap X Y f = dagger f := rfl

@[simp] theorem dagger_zero (X Y : C) : dagger (0 : X ⟶ Y) = 0 :=
  map_zero (daggerMap X Y)

theorem dagger_neg (f : X ⟶ Y) : dagger (-f) = -dagger f :=
  map_neg (daggerMap X Y) f

theorem dagger_sub (f g : X ⟶ Y) : dagger (f - g) = dagger f - dagger g :=
  map_sub (daggerMap X Y) f g

theorem dagger_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    dagger (∑ i ∈ s, f i) = ∑ i ∈ s, dagger (f i) :=
  map_sum (daggerMap X Y) f s

theorem dagger_eq_zero_iff (f : X ⟶ Y) : dagger f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [← DaggerCategory.dagger_dagger f, h, dagger_zero]
  · rintro rfl
    exact dagger_zero _ _

end CatLib
