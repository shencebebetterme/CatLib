/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.Compatible
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract

/-! # Finite simple decompositions with Schur's lemma

Outside abelian categories a decomposition into simples alone need not
imply that nonzero maps between simple objects are invertible.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits

/-- Finite simple decompositions and Schur’s lemma on the summands. -/
class HasSchurDecomposition (C : Type*) [Category* C] [HasZeroMorphisms C] : Prop
    extends HasSimpleBiproducts C where
  isIso_of_ne_zero : ∀ {X Y : C}, Simple X → Simple Y → ∀ {f : X ⟶ Y}, f ≠ 0 → IsIso f

theorem HasSchurDecomposition.ofAbelian {C : Type*} [Category* C] [Abelian C]
    (ss : ∀ X : C, IsFiniteSemisimple X) : HasSchurDecomposition C where
  decompose X := (hasSimpleBiproduct_iff X).mpr (ss X)
  isIso_of_ne_zero := by
    intro X Y hX hY f h
    exact isIso_of_hom_simple h

namespace HasSimpleBiproducts
universe v u
variable {C : Type u} [Category.{v} C]

section Preadditive

variable [Preadditive C]

/-- The identity of a semisimple object is a sum of projections followed by injections through
simple objects. -/
theorem _root_.CatLib.HasSimpleBiproduct.exists_total {X : C} (h : HasSimpleBiproduct X) :
    ∃ (n : ℕ) (f : Fin n → C) (p : ∀ i, X ⟶ f i) (s : ∀ i, f i ⟶ X),
      (∀ i, Simple (f i)) ∧ (∀ i, s i ≫ p i = 𝟙 (f i)) ∧ ∑ i, p i ≫ s i = 𝟙 X := by
  obtain ⟨n, f, b, hf, ⟨hb⟩, ⟨e⟩⟩ := h
  refine ⟨n, f, fun i => e.hom ≫ b.π i, fun i => b.ι i ≫ e.inv, hf,
    fun i => by simp, ?_⟩
  have := congrArg (fun x => e.hom ≫ x ≫ e.inv) (IsBilimit.total hb)
  simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this

theorem exists_simple_retract_comp_ne_zero [HasSimpleBiproducts C] {X Y : C} {f : X ⟶ Y}
    (hf : f ≠ 0) :
    ∃ (S : C) (_ : Simple S) (r : Retract S X), r.i ≫ f ≠ 0 := by
  obtain ⟨n, g, p, s, hg, hsp, htot⟩ :=
    (HasSimpleBiproducts.decompose X).exists_total
  obtain ⟨i, hi⟩ : ∃ i, s i ≫ f ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← Category.id_comp f, ← htot, Preadditive.sum_comp]
    simp [hall]
  exact ⟨g i, hg i, ⟨s i, p i, hsp i⟩, hi⟩

theorem exists_simple_retract_of_comp_ne_zero [HasSimpleBiproducts C] {X Y : C} {f : X ⟶ Y}
    (hf : f ≠ 0) :
    ∃ (S : C) (_ : Simple S) (r : Retract S Y), f ≫ r.r ≠ 0 := by
  obtain ⟨n, g, p, s, hg, hsp, htot⟩ :=
    (HasSimpleBiproducts.decompose Y).exists_total
  obtain ⟨i, hi⟩ : ∃ i, f ≫ p i ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← Category.comp_id f, ← htot, Preadditive.comp_sum]
    simp [reassoc_of% hall]
  exact ⟨g i, hg i, ⟨s i, p i, hsp i⟩, hi⟩

end Preadditive

end HasSimpleBiproducts

namespace HasSchurDecomposition
variable {C : Type*} [Category* C] [Preadditive C]

/-- If the nonzero maps between simple summands are closed under composition,
every nonzero map between simples is mono, hence an isomorphism. -/
theorem of_comp_ne_zero [HasSimpleBiproducts C]
    (h : ∀ {K L M : C} [Simple K] [Simple L] [Simple M] {f : K ⟶ L} {g : L ⟶ M},
      f ≠ 0 → g ≠ 0 → f ≫ g ≠ 0) : HasSchurDecomposition C where
  isIso_of_ne_zero := by
    intro S T hS hT f hf
    have : Mono f := Preadditive.mono_of_cancel_zero f fun {Z} g hg => by
      by_contra hg0
      obtain ⟨U, hU, r, hι⟩ := HasSimpleBiproducts.exists_simple_retract_comp_ne_zero hg0
      exact h hι hf (by rw [Category.assoc, hg, comp_zero])
    exact (Simple.mono_isIso_iff_nonzero f).2 hf

variable [HasSchurDecomposition C]

/-- Nonzero maps between simple objects are closed under composition. -/
theorem comp_ne_zero {K L M : C} [Simple K] [Simple L] [Simple M] {f : K ⟶ L} {g : L ⟶ M}
    (hf : f ≠ 0) (hg : g ≠ 0) : f ≫ g ≠ 0 := by
  have := isIso_of_ne_zero ‹_› ‹_› hf
  exact fun h => hg ((cancel_epi f).mp (h.trans (comp_zero ..).symm))

/-- A nonzero map from a simple object has a retraction, without abelianness. -/
theorem exists_retraction_of_simple {S X : C} [Simple S] {f : S ⟶ X} (hf : f ≠ 0) :
    ∃ r : X ⟶ S, f ≫ r = 𝟙 S := by
  obtain ⟨T, hT, r, hr⟩ := HasSimpleBiproducts.exists_simple_retract_of_comp_ne_zero hf
  have := isIso_of_ne_zero ‹_› hT hr
  exact ⟨r.r ≫ inv (f ≫ r.r), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

end HasSchurDecomposition
end CatLib
