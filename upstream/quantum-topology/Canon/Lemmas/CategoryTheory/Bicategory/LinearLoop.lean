/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The two loops of a 1-morphism with a two-sided adjoint, in a bicategory with linear categories
of 1-morphisms.
-/
public import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
public import Mathlib.Algebra.Field.Defs
public import Mathlib.CategoryTheory.Linear.Basic

@[expose] public section
/-! # The loops of a 1-morphism whose endomorphisms are scalars -/

namespace CategoryTheory.Bicategory

universe w v u u₁

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
variable {k : Type u₁} [Field k] [∀ a b : C, Linear k (a ⟶ b)]
variable {A B : C} {f f' : A ⟶ B} {g g' : B ⟶ A} {h h' : A ⟶ B}

/-- Two choices of a right adjoint, a right adjoint of it and an isomorphism, for two isomorphic
1-morphisms `f` and `f'`, where every endomorphism of `f` is a scalar multiple of the identity:
some scalar `c` carries the loop of the first choice on the source to that of the second, and
the loop of the second choice on the target to that of the first. -/
theorem exists_smul_loops
    (hl : ∀ {a b c : C} (p : a ⟶ b) {q r : b ⟶ c} (t : k) (η : q ⟶ r), p ◁ (t • η) = t • p ◁ η)
    (hr : ∀ {a b c : C} {p q : a ⟶ b} (t : k) (η : p ⟶ q) (r : b ⟶ c), (t • η) ▷ r = t • η ▷ r)
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (i : f ≅ h) (adj₁' : f' ⊣ g') (adj₂' : g' ⊣ h') (i' : f' ≅ h')
    (e : f ≅ f') (hf : ∀ φ : f ⟶ f, ∃ c : k, φ = c • 𝟙 f) :
    ∃ c : k,
      adj₁'.unit ≫ i'.hom ▷ g' ≫ adj₂'.counit = c • (adj₁.unit ≫ i.hom ▷ g ≫ adj₂.counit) ∧
      adj₂.unit ≫ g ◁ i.inv ≫ adj₁.counit = c • (adj₂'.unit ≫ g' ◁ i'.inv ≫ adj₁'.counit) := by
  obtain ⟨c, hc⟩ := hf (loopComparison adj₁ adj₂ i adj₁' adj₂' i' e)
  refine ⟨c, ?_, ?_⟩
  · rw [sourceLoop_eq adj₁ adj₂ i adj₁' adj₂' i' e, hc]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, hr]
  · rw [targetLoop_eq adj₁ adj₂ i adj₁' adj₂' i' e, hc]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      Iso.inv_hom_id, hl]

end CategoryTheory.Bicategory
