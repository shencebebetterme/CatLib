/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Condensates of one object and their condensation monads.
-/
public import CatLib.TwoCategory.Classification.WeakEquivalence

@[expose] public section
/-! # Condensations -/

universe w u

open CategoryTheory Bicategory Limits CatLib.TwoCategory

namespace CatLib.TwoCategory.WeakEquivalence

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k}

/-- An object is a condensate of sums of copies of `x` exactly when it is the target of a
condensation of `x`. -/
theorem isCondensate_const_iff {x y : B} [HasFiniteBiproducts (y ⟶ x)]
    [HasFiniteBiproducts (x ⟶ y)] :
    B.IsCondensate (fun _ : PUnit.{1} => x) y ↔
      ∃ (f : y ⟶ x) (g : x ⟶ y) (s : 𝟙 y ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 y), s ≫ r = 𝟙 (𝟙 y) := by
  classical
  refine ⟨?_, fun ⟨f, g, s, r, h⟩ => ⟨1, fun _ => PUnit.unit, fun _ => f, fun _ => g, fun _ => s,
    fun _ => r, by simpa using h⟩⟩
  rintro ⟨n, a, f, g, s, r, h⟩
  refine ⟨⨁ f, ⨁ g, ∑ i, s i ≫ biproduct.ι f i ▷ g i ≫ (⨁ f) ◁ biproduct.ι g i,
    ∑ i, (⨁ f) ◁ biproduct.π g i ≫ biproduct.π f i ▷ g i ≫ r i, ?_⟩
  rw [← h, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, biproduct.ι_π_self,
      Bicategory.whiskerLeft_id, Category.id_comp, ← Bicategory.comp_whiskerRight_assoc,
      Bicategory.id_whiskerRight]
  · intro j _ hj
    have h0 : (⨁ f) ◁ (0 : g i ⟶ g j) = 0 := by
      simpa using CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul (k := k) (⨁ f) (0 : k) (0 : g i ⟶ g j)
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, biproduct.ι_π_ne _ hj.symm,
      h0, zero_comp, comp_zero]
  · simp

variable {ι : Type} {D E : LinearGrayCat.{w, u} k ι}

end CatLib.TwoCategory.WeakEquivalence
