/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Calculus in the formal extension of a preadditive (monoidal) category.
-/
public import CatLib.TensorCategory.FormalExt

@[expose] public section
/-! # Lemmas on the formal extension of a category -/

namespace CatLib.TensorCategory

namespace FormalExt

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The coefficients of a composite in the formal extension: the Cauchy product. -/
theorem comp_apply {X Y Z : FormalExt C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ g) n = ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2 := rfl

/-- The coefficients of an identity of the formal extension. -/
theorem id_apply (X : FormalExt C) (n : ℕ) :
    (𝟙 X : X ⟶ X) n = if n = 0 then 𝟙 X.as else 0 := rfl

/-- The coefficients of a constant series. -/
theorem const_apply {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    const f n = if n = 0 then f else 0 := rfl

/-- The constant coefficient of a constant series. -/
theorem const_apply_zero {X Y : C} (f : X ⟶ Y) : const f 0 = f := rfl

/-- Two morphisms of the formal extension with the same coefficients are equal. -/
theorem hom_ext {X Y : FormalExt C} {f g : X ⟶ Y} (h : ∀ n, f n = g n) : f = g := funext h

/-- The constant coefficient of a composite is the composite of the constant coefficients. -/
theorem comp_apply_zero {X Y Z : FormalExt C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) 0 = f 0 ≫ g 0 := by
  rw [comp_apply]
  simp

/-- Composition with a constant series on the left acts coefficientwise. -/
theorem const_comp_apply {X Y : C} {Z : FormalExt C} (f : X ⟶ Y) (g : of Y ⟶ Z) (n : ℕ) :
    (const f ≫ g) n = f ≫ g n :=
  Cauchy.const_comp f g n

/-- Composition with a constant series on the right acts coefficientwise. -/
theorem comp_const_apply {X : FormalExt C} {Y Z : C} (f : X ⟶ of Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ const g) n = f n ≫ g :=
  Cauchy.comp_const f g n

/-- The constant coefficient of the inverse of an isomorphism of the formal extension is the
inverse of its constant coefficient. -/
theorem iso_hom_inv_zero {X Y : FormalExt C} (e : X ≅ Y) : e.hom 0 ≫ e.inv 0 = 𝟙 X.as := by
  rw [← comp_apply_zero, e.hom_inv_id]
  rfl

/-- If the constant coefficient of an isomorphism is an identity, so is that of its inverse. -/
theorem iso_inv_zero_of_hom_zero {X : C} (e : of X ≅ of X) (h : e.hom 0 = 𝟙 X) :
    e.inv 0 = 𝟙 X := by
  have := iso_hom_inv_zero e
  rw [h] at this
  simpa using this

/-- A family of morphisms commuting with two series against every constant series commutes
with them as a series: naturality extends from constant series to all series. -/
theorem series_naturality {A A' B B' : C} (s : of A ⟶ of A') (t : of B ⟶ of B')
    (f : of A ⟶ of B) (f' : of A' ⟶ of B')
    (h : ∀ i, const (f i) ≫ t = s ≫ const (f' i)) : f ≫ t = s ≫ f' := by
  apply hom_ext
  intro n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro p _
  have := congrFun (h p.2) p.1
  rw [const_comp_apply, comp_const_apply] at this
  exact this

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- Left whiskering in the formal extension preserves identities. -/
theorem whiskerLeft_id (X Y : C) : whiskerLeft X (𝟙 (of Y)) = 𝟙 (of (X ⊗ Y)) := by
  apply hom_ext
  intro n
  by_cases h : n = 0 <;> simp [whiskerLeft, id_apply, h]

/-- Right whiskering in the formal extension preserves identities. -/
theorem whiskerRight_id (X Y : C) : whiskerRight (𝟙 (of X)) Y = 𝟙 (of (X ⊗ Y)) := by
  apply hom_ext
  intro n
  by_cases h : n = 0 <;> simp [whiskerRight, id_apply, h]

/-- Left whiskering in the formal extension preserves composition. -/
theorem whiskerLeft_comp (W : C) {X Y Z : C} (f : of X ⟶ of Y) (g : of Y ⟶ of Z) :
    whiskerLeft W (f ≫ g) = whiskerLeft W f ≫ whiskerLeft W g := by
  apply hom_ext
  intro n
  simp [whiskerLeft, comp_apply, CategoryTheory.whiskerLeft_sum]

/-- Right whiskering in the formal extension preserves composition. -/
theorem whiskerRight_comp {X Y Z : C} (f : of X ⟶ of Y) (g : of Y ⟶ of Z) (W : C) :
    whiskerRight (f ≫ g) W = whiskerRight f W ≫ whiskerRight g W := by
  apply hom_ext
  intro n
  simp [whiskerRight, comp_apply, CategoryTheory.sum_whiskerRight]

/-- Left whiskering of an isomorphism of the formal extension. -/
def whiskerLeftIso (W : C) {X Y : C} (e : of X ≅ of Y) : of (W ⊗ X) ≅ of (W ⊗ Y) where
  hom := whiskerLeft W e.hom
  inv := whiskerLeft W e.inv
  hom_inv_id := by rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id]
  inv_hom_id := by rw [← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id]

/-- Right whiskering of an isomorphism of the formal extension. -/
def whiskerRightIso {X Y : C} (e : of X ≅ of Y) (W : C) : of (X ⊗ W) ≅ of (Y ⊗ W) where
  hom := whiskerRight e.hom W
  inv := whiskerRight e.inv W
  hom_inv_id := by rw [← whiskerRight_comp, e.hom_inv_id, whiskerRight_id]
  inv_hom_id := by rw [← whiskerRight_comp, e.inv_hom_id, whiskerRight_id]

omit [MonoidalPreadditive C] in
/-- The interchange law for the coefficientwise whiskerings of two series. -/
theorem whisker_exchange {W X Y Z : C} (f : of W ⟶ of X) (g : of Y ⟶ of Z) :
    whiskerLeft W g ≫ whiskerRight f Z = whiskerRight f Y ≫ whiskerLeft X g := by
  apply hom_ext
  intro n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro p _
  exact MonoidalCategory.whisker_exchange (f p.1) (g p.2)

end Monoidal

section Gauge

variable [MonoidalCategory C]

/-- A family `μ X Y` that commutes with constant series `f ⊗ g` commutes with right
whiskerings of arbitrary series. -/
theorem natural_whiskerRight (μ : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y))
    (hnat : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      const (MonoidalCategoryStruct.tensorHom f g) ≫ μ Y₁ Y₂ =
        μ X₁ X₂ ≫ const (MonoidalCategoryStruct.tensorHom f g))
    {X Y : C} (f : of X ⟶ of Y) (Z : C) :
    whiskerRight f Z ≫ μ Y Z = μ X Z ≫ whiskerRight f Z := by
  apply series_naturality
  intro i
  have := hnat (f i) (𝟙 Z)
  simpa [whiskerRight] using this

/-- A family `μ X Y` that commutes with constant series `f ⊗ g` commutes with left
whiskerings of arbitrary series. -/
theorem natural_whiskerLeft (μ : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y))
    (hnat : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      const (MonoidalCategoryStruct.tensorHom f g) ≫ μ Y₁ Y₂ =
        μ X₁ X₂ ≫ const (MonoidalCategoryStruct.tensorHom f g))
    (X : C) {Y Z : C} (f : of Y ⟶ of Z) :
    whiskerLeft X f ≫ μ X Z = μ X Y ≫ whiskerLeft X f := by
  apply series_naturality
  intro i
  have := hnat (𝟙 X) (f i)
  simpa [whiskerLeft] using this

end Gauge

end FormalExt

end CatLib.TensorCategory
