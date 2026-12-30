/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section
/-!
# Splitting families of linear categories

A family of objects splits a linear category over a field if the objects have only scalar
endomorphisms, there are no maps between distinct members and the identity of every object is a
linear combination of maps factoring through members.
-/

open CategoryTheory

namespace CatLib.FusionCategory

universe u v w

/-- The family `s` splits the linear category `C`: it is orthogonal, its members are nonzero with
only scalar endomorphisms, and every identity lies in the span of the maps that factor through a
member. In the additive idempotent complete case this says that `C` is semisimple with the members
as its absolutely simple objects, one in each class. -/
structure IsSplittingFamily (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {ι : Type w} (s : ι → C) : Prop where
  eq_zero : ∀ i j, i ≠ j → ∀ f : s i ⟶ s j, f = 0
  exists_smul : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 (s i)
  id_ne_zero : ∀ i, 𝟙 (s i) ≠ 0
  id_mem_span : ∀ X : C,
    𝟙 X ∈ Submodule.span k {f | ∃ i, ∃ u : X ⟶ s i, ∃ v : s i ⟶ X, u ≫ v = f}

/-- Relabelling a splitting family along an equivalence preserves all four axioms. -/
theorem IsSplittingFamily.reindex {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {ι κ : Type*} {s : ι → C}
    (h : IsSplittingFamily k s) (e : κ ≃ ι) : IsSplittingFamily k (s ∘ e) where
  eq_zero i j hij := h.eq_zero _ _ (e.injective.ne hij)
  exists_smul i := h.exists_smul _
  id_ne_zero i := h.id_ne_zero _
  id_mem_span X := by
    refine Submodule.span_mono ?_ (h.id_mem_span X)
    rintro f ⟨i, p, q, rfl⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, p, q, rfl⟩

end CatLib.FusionCategory
