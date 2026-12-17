/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:46:20 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! # Descent from a family of generators in a closed monoidal category

To factor a bilinear map through a subobject it suffices to factor it
on every pair of generators. Currying reduces this to the lifting property
of an epimorphism against a monomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorGenerators
open CategoryTheory MonoidalCategory MonoidalClosed Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalClosed C] {J : Type} [HasCoproducts.{0} C] {P : J → C} {R T B X : C}
    (ι : ∀ j, P j ⟶ R) [Epi (Sigma.desc ι)]

omit [Abelian C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C] in
theorem ext {f g : R ⟶ B} (h : ∀ i, ι i ≫ f = ι i ≫ g) : f = g := by
  apply (cancel_epi (Sigma.desc ι)).mp
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, h]

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C] in
theorem factor (m : T ⟶ B) [Mono m] (f : R ⟶ B)
    (h : ∀ i, ∃ u : P i ⟶ T, u ≫ m = ι i ≫ f) : ∃ u, u ≫ m = f := by
  choose u hu using h
  have sq : CommSq (Sigma.desc u) (Sigma.desc ι) m f := by
    constructor
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, hu]
  let := strongEpi_of_epi (Sigma.desc ι)
  let := StrongEpi.llp (f := Sigma.desc ι) m
  exact ⟨sq.lift, sq.fac_right⟩

omit [Abelian C] [BraidedCategory C] in
theorem left_ext {f g : X ⊗ R ⟶ B} (h : ∀ j, X ◁ ι j ≫ f = X ◁ ι j ≫ g) :
    f = g := by
  apply curry_injective
  apply ext ι
  intro i
  rw [← curry_natural_left, ← curry_natural_left, h]

omit [BraidedCategory C] in
theorem left_factor (m : T ⟶ B) [Mono m] (f : X ⊗ R ⟶ B)
    (h : ∀ i, ∃ u : X ⊗ P i ⟶ T, u ≫ m = X ◁ ι i ≫ f) : ∃ u, u ≫ m = f := by
  have hc (i) : ∃ u, u ≫ (ihom X).map m = ι i ≫ curry f := by
    obtain ⟨u, hu⟩ := h i
    exact ⟨curry u, by rw [← curry_natural_right, hu, curry_natural_left]⟩
  obtain ⟨u, hu⟩ := factor ι _ _ hc
  exact ⟨uncurry u, by rw [← uncurry_natural_right, hu, uncurry_curry]⟩

omit [Abelian C] in
theorem tensor_ext {f g : R ⊗ R ⟶ B}
    (h : ∀ i j, (ι i ⊗ₘ ι j) ≫ f = (ι i ⊗ₘ ι j) ≫ g) : f = g := by
  apply (cancel_epi (β_ R R).hom).mp
  apply left_ext ι
  intro i
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc]
  apply congrArg ((β_ R (P i)).hom ≫ ·)
  apply left_ext ι
  intro j
  rw [← Category.assoc, ← Category.assoc, ← tensorHom_def', h]

theorem tensor_factor (m : T ⟶ B) [Mono m] (f : R ⊗ R ⟶ B)
    (h : ∀ i j, ∃ u : P i ⊗ P j ⟶ T, u ≫ m = (ι i ⊗ₘ ι j) ≫ f) :
    ∃ u, u ≫ m = f := by
  have hr (i) : ∃ u, u ≫ m = R ◁ ι i ≫ (β_ R R).hom ≫ f := by
    have hl (j) : ∃ u, u ≫ m = P i ◁ ι j ≫ ι i ▷ R ≫ f := by
      rw [← Category.assoc, ← tensorHom_def']
      exact h i j
    obtain ⟨u, hu⟩ := left_factor ι _ _ hl
    refine ⟨(β_ R (P i)).hom ≫ u, ?_⟩
    rw [Category.assoc, hu, BraidedCategory.braiding_naturality_right_assoc]
  obtain ⟨u, hu⟩ := left_factor ι _ _ hr
  exact ⟨(β_ R R).inv ≫ u, by rw [Category.assoc, hu, Iso.inv_hom_id_assoc]⟩

end CatLib.TensorGenerators
