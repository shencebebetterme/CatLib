/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:53:48 +08:00
-/
module

public import CatLib.Classification.FiniteRepresentatives
public import CatLib.TensorCategory.Classification
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Linear tensor classes and uniform bounds on families -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v w

variable (k : Type w) [Field k]

/-- Linear tensor equivalence in an indexed family. An index can also carry
a marking, rank bound or any other property forgotten by the relation. -/
def tensorFamilySetoid {J : Type*} (C : J → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] :
    Setoid J where
  r P Q := ∃ E : (C P) ≌ (C Q), E.functor.Linear k ∧ Nonempty E.functor.Monoidal
  iseqv := by
    constructor
    · intro P
      exact ⟨CategoryTheory.Equivalence.refl,
        inferInstanceAs ((𝟭 (C P)).Linear k), ⟨inferInstanceAs (𝟭 (C P)).Monoidal⟩⟩
    · rintro P Q ⟨E,lin,⟨mon⟩⟩
      let := E.inverseMonoidal
      exact ⟨E.symm, inferInstanceAs (E.inverse.Linear k), ⟨inferInstance⟩⟩
    · rintro P Q S ⟨E,lin,⟨mon⟩⟩ ⟨F,lin',⟨mon'⟩⟩
      exact ⟨E.trans F, inferInstanceAs ((E.functor ⋙ F.functor).Linear k), ⟨inferInstance⟩⟩

/-- Linear monoidal equivalence of fusion categories. -/
def FusionModel.tensorSetoid : Setoid (FusionModel.{u,v,w} k) :=
  tensorFamilySetoid k (fun P : FusionModel k => P.carrier)

/-- A single finite quotient bounds the size of pairwise inequivalent families.
The index can contain both a structure and proofs of its constraints. -/
theorem exists_bound_of_finite_quotient {I : Type*} (s : Setoid I) (h : Finite (Quotient s)) :
    ∃ N : ℕ, ∀ X : Fin (N + 1) → I, ∃ i j, i ≠ j ∧ s.r (X i) (X j) := by
  let := Fintype.ofFinite (Quotient s)
  refine ⟨Fintype.card (Quotient s),fun X => ?_⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => Quotient.mk s (X i))
    (by simp)
  exact ⟨i,j,ne,Quotient.exact e⟩

/-- The pigeonhole formulation also suffices for finiteness of the quotient.
Choose representatives only for the terms of a hypothetical injection. -/
theorem finite_quotient_of_bound {I : Type*} (s : Setoid I)
    (h : ∃ N : ℕ, ∀ X : Fin (N + 1) → I, ∃ i j, i ≠ j ∧ s.r (X i) (X j)) :
    Finite (Quotient s) := by
  by_contra! hi
  let e := Infinite.natEmbedding (Quotient s)
  obtain ⟨N, h⟩ := h
  obtain ⟨i, j, ne, r⟩ := h fun i => (e i.val).out
  apply ne
  apply Fin.ext
  apply e.injective
  exact (e i.val).out_eq.symm.trans ((Quotient.sound r).trans (e j.val).out_eq)

end CatLib
