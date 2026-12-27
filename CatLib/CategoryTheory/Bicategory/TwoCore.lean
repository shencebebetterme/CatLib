/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Biequivalence
/-
The core of a bicategory.
-/
public import CatLib.CategoryTheory.Bicategory.Basic

@[expose] public section
/-! # The core of a bicategory -/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- An adjoint equivalence gives an equivalence of 1-cells. -/
theorem Equivalence.isEquivalence {a b : B} (e : Bicategory.Equivalence a b) :
    IsEquivalence e.hom := ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- An identity 1-morphism is an equivalence. -/
theorem IsEquivalence.id (a : B) : IsEquivalence (𝟙 a) :=
  (Bicategory.Equivalence.id a).isEquivalence

/-- A composite of two equivalences is an equivalence. -/
theorem IsEquivalence.comp {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (hf : IsEquivalence f)
    (hg : IsEquivalence g) : IsEquivalence (f ≫ g) := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  obtain ⟨g', ⟨η'⟩, ⟨ε'⟩⟩ := hg
  exact (CatLib.TwoCategory.chain (.mkOfAdjointifyCounit η ε)
    (.mkOfAdjointifyCounit η' ε')).isEquivalence

/-- A 1-morphism isomorphic to an equivalence is an equivalence. -/
theorem IsEquivalence.of_iso {a b : B} {f f' : a ⟶ b} (e : f ≅ f') (h : IsEquivalence f) :
    IsEquivalence f' := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨g, ⟨η ≪≫ whiskerRightIso e g⟩, ⟨whiskerLeftIso g e.symm ≪≫ ε⟩⟩

/-- An equivalence has an inverse that is an equivalence. -/
theorem IsEquivalence.exists_inverse {a b : B} {f : a ⟶ b} (h : IsEquivalence f) :
    ∃ g : b ⟶ a, IsEquivalence g ∧ Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨g, ⟨f, ⟨ε.symm⟩, ⟨η.symm⟩⟩, ⟨η⟩, ⟨ε⟩⟩

/-- A 1-morphism is an equivalence exactly when it is isomorphic to the 1-morphism of an
adjoint equivalence. -/
theorem isEquivalence_iff_exists_equivalence {a b : B} (f : a ⟶ b) :
    IsEquivalence f ↔ ∃ e : Bicategory.Equivalence a b, Nonempty (e.hom ≅ f) := by
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    exact ⟨Equivalence.mkOfAdjointifyCounit η ε, ⟨Iso.refl _⟩⟩
  · rintro ⟨e, ⟨i⟩⟩
    exact IsEquivalence.of_iso i e.isEquivalence

variable {a b : B} {f : a ⟶ b}

/-- Composition with an equivalence on the left is an equivalence of categories. -/
theorem IsEquivalence.precomp (h : Bicategory.IsEquivalence f) (c : B) :
    (Bicategory.precomp c f).IsEquivalence := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact (CatLib.TwoCategory.precompInvEquivalence (Bicategory.Equivalence.mkOfAdjointifyCounit η ε) c).isEquivalence_inverse

/-- Composition with an equivalence on the right is an equivalence of categories. -/
theorem IsEquivalence.postcomp (h : Bicategory.IsEquivalence f) (c : B) :
    (Bicategory.postcomp c f).IsEquivalence := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact (CatLib.TwoCategory.postcompEquivalence (Bicategory.Equivalence.mkOfAdjointifyCounit η ε) c).isEquivalence_functor

/-- Whiskering by an equivalence on the left is injective. -/
theorem IsEquivalence.whiskerLeft_injective (h : Bicategory.IsEquivalence f) {c : B} {g g' : b ⟶ c} :
    Function.Injective fun η : g ⟶ g' => f ◁ η :=
  have := h.precomp c
  (Bicategory.precomp c f).map_injective

/-- Whiskering by an equivalence on the right is injective. -/
theorem IsEquivalence.whiskerRight_injective (h : Bicategory.IsEquivalence f) {c : B} {g g' : c ⟶ a} :
    Function.Injective fun η : g ⟶ g' => η ▷ f :=
  have := h.postcomp c
  (Bicategory.postcomp c f).map_injective

end CategoryTheory.Bicategory
