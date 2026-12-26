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

open ZeroObject in
/-- A simple object has finite length, provided the category has a zero object: the
series is `0 ⊂ X`. -/
theorem HasFiniteLength.of_simple [HasZeroObject C] (X : C) [Simple X] : HasFiniteLength X := by
  refine HasFiniteLength.step (0 : (0 : C) ⟶ X) (𝟙 X) (by simp) inferInstance ?_
    (HasFiniteLength.zero _ (isZero_zero C)) inferInstance
  exact ⟨CokernelCofork.IsColimit.ofId _ rfl⟩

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

/-- In an abelian category, a subobject of an object of finite length has finite length. -/
theorem HasFiniteLength.of_mono {X Y : C} (f : X ⟶ Y) [Mono f] (h : HasFiniteLength Y) :
    HasFiniteLength X := by
  obtain ⟨n, hn⟩ := (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) Y).1 h
  exact (hasFiniteLength_iff_exists_compositionValue _ X).2 (hn.exists_of_mono f)

/-- In an abelian category, a quotient of an object of finite length has finite length. -/
theorem HasFiniteLength.of_epi {X Y : C} (f : X ⟶ Y) [Epi f] (h : HasFiniteLength X) :
    HasFiniteLength Y := by
  obtain ⟨n, hn⟩ := (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) X).1 h
  exact (hasFiniteLength_iff_exists_compositionValue _ Y).2 (hn.exists_of_epi f)

/-- In an abelian category, the middle term of a short exact sequence has finite length
exactly when both ends have finite length. -/
theorem hasFiniteLength_iff_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    HasFiniteLength S.X₂ ↔ HasFiniteLength S.X₁ ∧ HasFiniteLength S.X₃ := by
  constructor
  · intro h
    have := hS.mono_f
    have := hS.epi_g
    exact ⟨h.of_mono S.f, h.of_epi S.g⟩
  · rintro ⟨h₁, h₃⟩
    obtain ⟨n, hn⟩ :=
      (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) S.X₁).1 h₁
    obtain ⟨m, hm⟩ :=
      (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) S.X₃).1 h₃
    exact (hasFiniteLength_iff_exists_compositionValue _ S.X₂).2
      ⟨n + m, CompositionValue.of_shortExact hS hn hm⟩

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
