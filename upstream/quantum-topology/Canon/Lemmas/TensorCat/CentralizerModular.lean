/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The centralizer of a fusion subcategory of a modular category.
-/
public import Canon.Lemmas.Pivotal.DoubleCentralizer
public import Canon.Lemmas.Semisimple.SchurFamily
public import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
public import Canon.Lemmas.TensorCat.FullSubcategory
public import Canon.Lemmas.TensorCat.ModularityCriterion
public import Canon.Lemmas.TensorCat.SubcategoryCentralizer
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section
/-! # Centralizers in a modular category -/

open CategoryTheory MonoidalCategory BraidedCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

section Simples

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- In a semisimple, locally finite braided category over a field `k` whose tensor product is
additive, an object centralizes a class of objects stable under retracts as soon as it
centralizes the chosen representatives of the classes of simple objects that lie in it. -/
theorem centralizer_iff_forall_simpleClass (k : Type w) [Field k] [Linear k C]
    [IsLocallyFinite k C] [BraidedCategory C] [IsSemisimple C]
    [MonoidalPreadditive C] (P : ObjectProperty C) [P.IsStableUnderRetracts] (X : C) :
    centralizer P X ↔ ∀ a : SimpleClass C, P a.out → Centralize X a.out := by
  refine ⟨fun h a ha => h a.out ha, fun h Y hY => ?_⟩
  obtain ⟨D⟩ := nonempty_decomposition_out k Y
  obtain ⟨b, hpt, ⟨hb⟩⟩ := D.exists_bicone
  rw [← hpt]
  exact (Centralize.of_isBilimit hb fun j =>
    (h (D.idx j) (P.prop_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩ hY)).symm).symm

/-- A fusion subcategory of a category with finite direct sums contains an object as soon as
it contains the chosen representatives of the classes of simple objects in a decomposition of
the object. -/
theorem IsThickMonoidal.prop_of_decomposition [Limits.HasFiniteProducts C]
    (P : ObjectProperty C) [IsThickMonoidal P] {Y : C}
    (D : Decomposition (fun a : SimpleClass C => a.out) Y) (h : ∀ j, P (D.idx j).out) : P Y := by
  obtain ⟨b, hpt, ⟨hb⟩⟩ := D.exists_bicone
  rw [← hpt]
  exact IsThickMonoidal.prop_of_bicone P b hb h

end Simples

end TensorCat
