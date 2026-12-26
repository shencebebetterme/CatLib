/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Semisimple.Fusion
public import Canon.Lemmas.TensorCat.SemisimpleDirectSum
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

@[expose] public section
/-! # Multiplicities of simple objects in a fusion category -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A direct sum of finitely many simple objects, given by a bilimit bicone, is isomorphic to
a chosen biproduct `⨁ S` of finitely many simple objects. -/
theorem IsSemisimpleObject.exists_iso_biproduct {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → C) (_ : HasBiproduct S) (_ : ∀ i, Simple (S i)),
      Nonempty (X ≅ ⨁ S) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  have : HasBiproduct S := HasBiproduct.mk ⟨b, hb⟩
  exact ⟨n, S, this, hS, ⟨e ≪≫ (biproduct.uniqueUpToIso S hb)⟩⟩

end

section LocallyFinite

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]

include k in
/-- In a locally finite semisimple linear category over an algebraically closed field, an
object with one-dimensional endomorphism space is simple. -/
theorem simple_of_finrank_end_eq_one (X : C) (h : finrank k (X ⟶ X) = 1) : Simple X := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k X)
  exact Semisimple.simple_of_finrank_end_eq_one (k := k) e h

end LocallyFinite

section Tensor

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

variable [IsMultitensor k C] [IsSemisimple C]

end Tensor

end TensorCat
