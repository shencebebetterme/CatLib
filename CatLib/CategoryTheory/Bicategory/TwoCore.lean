/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The core of a bicategory.
-/
public import CatLib.CategoryTheory.Bicategory.Basic

@[expose] public section
/-! # The core of a bicategory -/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- An identity 1-morphism is an equivalence. -/
theorem IsEquivalence.id (a : B) : IsEquivalence (𝟙 a) :=
  ⟨𝟙 a, ⟨(λ_ (𝟙 a)).symm⟩, ⟨λ_ (𝟙 a)⟩⟩

/-- A composite of two equivalences is an equivalence. -/
theorem IsEquivalence.comp {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (hf : IsEquivalence f)
    (hg : IsEquivalence g) : IsEquivalence (f ≫ g) := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  obtain ⟨g', ⟨η'⟩, ⟨ε'⟩⟩ := hg
  exact ⟨g' ≫ f',
    ⟨η ≪≫ whiskerLeftIso f ((λ_ f').symm ≪≫ whiskerRightIso η' f' ≪≫ α_ g g' f') ≪≫
      (α_ f g (g' ≫ f')).symm⟩,
    ⟨α_ g' f' (f ≫ g) ≪≫ whiskerLeftIso g' ((α_ f' f g).symm ≪≫ whiskerRightIso ε g ≪≫ λ_ g) ≪≫
      ε'⟩⟩

end CategoryTheory.Bicategory
