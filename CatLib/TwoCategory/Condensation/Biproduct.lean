/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Condensation.Basic
public import CatLib.TwoCategory.Linear
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Condensation from a finite resolution of the identity

A decomposition into composites through one object yields a single
condensation. Orthogonality of the biproduct maps cancels the mixed
terms. Neither adjoints nor a field are required.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Condensation
open CategoryTheory Bicategory Limits
variable {B : Type*} [Bicategory B] [∀ x y : B, Preadditive (x ⟶ y)] [LocallyAdditive B]

/-- A retract of a sum of composites is a retract of the composite of the sums. -/
def ofResolution {R c : B} {J : Type*} [Fintype J]
    {f : J → (c ⟶ R)} {g : J → (R ⟶ c)} [HasBiproduct f] [HasBiproduct g]
    (s : ∀ j, 𝟙 c ⟶ f j ≫ g j) (r : ∀ j, f j ≫ g j ⟶ 𝟙 c) (h : ∑ j, s j ≫ r j = 𝟙 (𝟙 c)) :
    Condensation R c := by
  classical
  let i j := biproduct.ι f j ▷ g j ≫ (⨁ f) ◁ biproduct.ι g j
  let p j := biproduct.π f j ▷ (⨁ g) ≫ f j ◁ biproduct.π g j
  have h₁ j : i j ≫ p j = 𝟙 _ := by
    simp only [i, p, Category.assoc]
    rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, ← comp_whiskerRight_assoc,
      biproduct.ι_π_self, biproduct.ι_π_self]
    simp
  have h₂ j l (hl : l ≠ j) : i j ≫ p l = 0 := by
    simp only [i, p, Category.assoc]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, biproduct.ι_π_ne f hl.symm]
    rw [show (0 : f j ⟶ f l) ▷ g j = 0 from (postcomp c (g j)).map_zero _ _, zero_comp]
  refine ⟨⨁ g, ⨁ f, ⟨∑ j, s j ≫ i j, ∑ j, p j ≫ r j, ?_⟩⟩
  rw [← h, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [Category.assoc, reassoc_of% h₁ j]
  · intro l _ hl
    rw [Category.assoc, reassoc_of% h₂ j l hl, zero_comp, comp_zero]
  · simp

end CatLib.TwoCategory.Condensation
