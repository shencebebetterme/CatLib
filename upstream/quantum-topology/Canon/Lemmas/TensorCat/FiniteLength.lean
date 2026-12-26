/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
General lemmas on objects of finite length and on semisimple objects.
-/
public import Canon.Lemmas.TensorCat.JordanHolder
public import Canon.Lemmas.TensorCat.SemisimpleDirectSum
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section
/-! # Objects of finite length and semisimple objects: first properties -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

end ZeroMorphisms

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a preadditive category with finite biproducts, a direct sum of finitely many simple
objects has finite length: the partial sums of the decomposition form a Jordan–Hölder
series. -/
theorem hasFiniteLength_of_exists_bicone_simple [HasFiniteBiproducts C] {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    HasFiniteLength X :=
  induction_simple_extension_of_exists_bicone HasFiniteLength.zero HasFiniteLength.step h

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C]

/-- An object has finite length exactly when it has a Jordan–Hölder series in the sense of
`TensorCat.CompositionValue`, whatever the weight `φ`: the two inductive definitions have
the same steps. -/
theorem hasFiniteLength_iff_exists_compositionValue [HasZeroMorphisms C] {A : Type w}
    [AddCommMonoid A] (φ : C → A) (X : C) :
    HasFiniteLength X ↔ ∃ a : A, CompositionValue φ X a := by
  constructor
  · intro h
    induction h with
    | zero X hX => exact ⟨0, CompositionValue.zero X hX⟩
    | step i p w hi hp _ hZ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨_, CompositionValue.step i p w hi hp ha hZ⟩
  · rintro ⟨a, ha⟩
    exact ha.induction HasFiniteLength.zero HasFiniteLength.step

variable [Abelian C]

/-- In an abelian category, an object has finite length exactly when it is Artinian and
Noetherian: its subobjects satisfy the descending and the ascending chain condition. -/
theorem hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject (X : C) :
    HasFiniteLength X ↔ IsArtinianObject X ∧ IsNoetherianObject X :=
  (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) X).trans
    (exists_compositionValue_iff_isArtinianObject_and_isNoetherianObject X)

end Abelian

section LocallyFinite

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

end LocallyFinite

end TensorCat
