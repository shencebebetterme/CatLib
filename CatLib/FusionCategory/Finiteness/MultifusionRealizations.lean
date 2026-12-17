/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:14:04 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.MultifusionCategorifications

/-! # Equivalence classes of multifusion categorifications (EGNO 9.1.4)

A realization remembers that the prescribed based ring occurs. The
equivalence relation is linear tensor equivalence, allowing the equivalence
to permute simple labels and the summands of the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory
universe u
variable {I : Type} [Finite I] {R : Type*} [Ring R]

/-- A multifusion category realizing a given based ring, with no choice of
marking retained. The tensor unit may be decomposable. -/
structure MultifusionRealization (B : BasedRingData I R) (k : Type) [Field k] where
  carrier : Type u
  [category : Category.{0} carrier]
  [fusion : MultifusionCategory k carrier]
  realizes : Nonempty (Categorification B k carrier)

attribute [instance] MultifusionRealization.category MultifusionRealization.fusion

/-- Equivalence of underlying linear tensor categories. -/
def multifusionRealizationSetoid (B : BasedRingData I R) (k : Type) [Field k] :
    Setoid (MultifusionRealization.{u} B k) where
  r P Q := ∃ E : P.carrier ≌ Q.carrier, E.functor.Linear k ∧ Nonempty E.functor.Monoidal
  iseqv := by
    constructor
    · intro P
      exact ⟨CategoryTheory.Equivalence.refl, inferInstanceAs ((𝟭 P.carrier).Linear k),
        ⟨inferInstanceAs (𝟭 P.carrier).Monoidal⟩⟩
    · rintro P Q ⟨E, lin, ⟨mon⟩⟩
      let := E.inverseMonoidal
      exact ⟨E.symm, inferInstanceAs (E.inverse.Linear k), ⟨inferInstance⟩⟩
    · rintro P Q S ⟨E, lin, ⟨mon⟩⟩ ⟨F, lin', ⟨mon'⟩⟩
      exact ⟨E.trans F, inferInstanceAs ((E.functor ⋙ F.functor).Linear k),
        ⟨inferInstanceAs (E.functor ⋙ F.functor).Monoidal⟩⟩

/-- For any fixed finite based ring there are finitely many equivalence
classes of multifusion categorifications, including disconnected ones. -/
theorem finite_multifusion_categorifications (B : BasedRingData I R) (k : Type)
    [Field k] [IsAlgClosed k] [CharZero k] :
    Finite (Quotient (multifusionRealizationSetoid.{u} B k)) := by
  classical
  obtain ⟨T, cover⟩ := finite_multifusion_family (fun P : MultifusionRealization.{u} B k => P.realizes.some)
  apply Finite.of_surjective (fun P : T => Quotient.mk (multifusionRealizationSetoid B k) P.val)
  intro z
  obtain ⟨X, rfl⟩ := Quotient.exists_rep z
  obtain ⟨P, hP, E, lin, mon⟩ := cover X
  exact ⟨⟨P, hP⟩, Quotient.sound ⟨E, lin, mon⟩⟩

end CatLib.Categorification
