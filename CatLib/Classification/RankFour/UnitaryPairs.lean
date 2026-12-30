/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:49:45 +08:00
-/
module

public import CatLib.Classification.RankFour.TensorCounts
public import CatLib.Classification.RankFour.SPrimeConjugate
public import CatLib.Classification.UnitaryModels

/-! # The two conjugate unitary forms of S′ and of adjoint E₈

Each pair consists of the displayed model and its complex conjugate.
The cubic associator detects conjugation for S′. For adjoint E₈ it is
detected by the central monodromy. Neither comparison assumes a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.Model
open CategoryTheory FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

universe u v

/-- Select the given model or conjugate all its scalar operations. -/
def unitaryPair (m : Model) : Bool → UnitaryRealization.{1,0} m.table_laws :=
  UnitaryRealization.pair m.unitaryRealization m.unitaryRealization.conjugate

variable {m : Model} (hm : m = .evenPartSPrime ∨ m = .adjointE8)
include hm

theorem pseudoUnitary_iff_pair (P : Realization ℂ m.table_laws) :
    IsPseudoUnitary P.C ↔ ∃! b, IsTensorEquivalent ℂ (m.unitaryPair b).C P.C := by
  apply UnitaryRealization.pseudoUnitary_iff_pair
  · have ne : ∀ Q : Realization.{1,0} ℂ m.table_laws,
        ¬ IsTensorEquivalent ℂ Q.C (Q.conjugate starRingAut).C := by
      rcases hm with rfl|rfl
      · exact SPrime.not_equivalent_conjugate
      · exact AdjointE8.not_equivalent_star
    exact ne m.unitaryRealization.toRealization
  · change perronCount m = 2
    rw [perronCount_eq m]
    rcases hm with rfl|rfl <;> decide

theorem unitary_of_pair (P : Realization ℂ m.table_laws) (p : IsPseudoUnitary P.C) :
    Nonempty (GradedHilbert.UnitaryModel P.C) := by
  obtain ⟨_,e,_⟩ := (pseudoUnitary_iff_pair hm P).mp p
  exact GradedHilbert.UnitaryModel.of_tensor_equivalence e

/-- Unitary tensor classes, with no marking constraint, in any universes. -/
def pairClasses :
    Quotient (UnitaryRealization.tensorSetoid.{u,v} m.table_laws) ≃ Bool :=
  UnitaryRealization.classesOfModels m.unitaryPair fun P =>
    (pseudoUnitary_iff_pair hm P.toRealization).mp (Unitary.pseudoUnitary P.C)

end CatLib.RankFour.Model
