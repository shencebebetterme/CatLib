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

/-- Linear monoidal equivalence of fusion categories. -/
def FusionModel.tensorSetoid : Setoid (FusionModel.{u,v,w} k) where
  r P Q := ∃ E : P.carrier ≌ Q.carrier, E.functor.Linear k ∧ Nonempty E.functor.Monoidal
  iseqv := by
    constructor
    · intro P
      exact ⟨CategoryTheory.Equivalence.refl,
        inferInstanceAs ((𝟭 P.carrier).Linear k), ⟨inferInstanceAs (𝟭 P.carrier).Monoidal⟩⟩
    · rintro P Q ⟨E,lin,⟨mon⟩⟩
      let := E.inverseMonoidal
      exact ⟨E.symm, inferInstanceAs (E.inverse.Linear k), ⟨inferInstance⟩⟩
    · rintro P Q S ⟨E,lin,⟨mon⟩⟩ ⟨F,lin',⟨mon'⟩⟩
      exact ⟨E.trans F, inferInstanceAs ((E.functor ⋙ F.functor).Linear k), ⟨inferInstance⟩⟩

/-- A single finite quotient bounds the size of pairwise inequivalent families.
The index can contain both a structure and proofs of its constraints. -/
theorem exists_bound_of_finite_quotient {I : Type*} (s : Setoid I) (h : Finite (Quotient s)) :
    ∃ N : ℕ, ∀ X : Fin (N + 1) → I, ∃ i j, i ≠ j ∧ s.r (X i) (X j) := by
  let := Fintype.ofFinite (Quotient s)
  refine ⟨Fintype.card (Quotient s),fun X => ?_⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => Quotient.mk s (X i))
    (by simp)
  exact ⟨i,j,ne,Quotient.exact e⟩

end CatLib
