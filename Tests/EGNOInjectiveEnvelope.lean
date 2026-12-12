import CatLib.CategoryTheory.Abelian.InjectiveEnvelope
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization

open CategoryTheory CatLib

universe u
variable {C : Type u} [SmallCategory C] [Abelian C]

-- EGNO takes these envelopes in Ind(Cᵒᵖ).
example (X : Ind Cᵒᵖ) :
    ∃ (I : Ind Cᵒᵖ) (i : X ⟶ I), Injective I ∧ Mono i ∧
      ∀ (Y : Ind Cᵒᵖ) (f : I ⟶ Y), Mono (i ≫ f) → Mono f :=
  exists_injective_envelope X

#print axioms maximal_mono_restriction
#print axioms exists_essential_quotient
#print axioms exists_injective_envelope
