/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:19:13 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Recognition
public import CatLib.FusionCategory.NearGroup.PseudoUnitary
public import CatLib.FusionCategory.FusionMultiplicity.ConjugateHilbert
public import CatLib.Classification.UnitaryModels

/-! # Unitary classes on the two order-four near-group rows

The vacuum distinguishes the pseudo-unitary conjugates. In the cyclic
case the two possible imaginary phases both occur on the positive
branch. The corresponding conjugate Hilbert models give both unitary
categories. For the Klein group there is a single unitary class.
-/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open CategoryTheory FusionMultiplicity TensorCategory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1350000

abbrev UnitaryMarks : Shape → Type
  | .klein => Unit
  | .cyclic => Bool

/-- The first bit records the algebraic conjugate of the vacuum. -/
def vacuumBit : (s : Shape) → Marks s → Bool
  | .klein, b => b
  | .cyclic, b => b.1

def positiveMark : (s : Shape) → UnitaryMarks s → Marks s
  | .klein, _ => false
  | .cyclic, b => (false,b)

def conjugateBit : (s : Shape) → UnitaryMarks s → Bool
  | .klein, _ => false
  | .cyclic, b => b

variable (s : Shape)

theorem positiveMark_injective : Function.Injective (positiveMark s) := by
  cases s
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ h => congrArg Prod.snd h

namespace Galois

def orientedModel (b : Bool) : UnitaryModel (Space s (Hilbert.conjugation b)) :=
  Hilbert.ofConjugateRecoupling (certificate s).recoupling (certificate s).adjoint b

/-- The positive Klein model and the two cyclic phase models, with
their induced based-ring identifications and actual daggers. -/
def orientedRealization (b : UnitaryMarks s) :
    FusionTable.UnitaryRealization.{1,0} (RankFive.table_laws (row s)) :=
  (RankFive.table_laws (row s)).unitaryRealization
    (realization s (Hilbert.conjugation (conjugateBit s b))).identification
    (orientedModel s (conjugateBit s b))

theorem parameter_conjugation (b : UnitaryMarks s) :
    parameter s (Hilbert.conjugation (conjugateBit s b)) = (choices s (positiveMark s b)).val := by
  cases s
  · rfl
  cases b
  · rfl
  apply Prod.ext
  · change star positiveVacuum = positiveVacuum
    simp [positiveVacuum]
  · change star Complex.I = -Complex.I
    simp

theorem realization_equiv (b : UnitaryMarks s) :
    IsTensorEquivalent ℂ (orientedRealization s b).C (representative s (positiveMark s b)).C :=
  (orientedModel s (conjugateBit s b)).tensorEquivalent.trans
    ((tensor_iff s _ _).mpr ((parameter_conjugation s b).trans (parameter_choice s _).symm))

theorem oriented_iff (b c : UnitaryMarks s) :
    IsTensorEquivalent ℂ (orientedRealization s b).C (orientedRealization s c).C ↔ b = c := by
  constructor
  · intro e
    exact positiveMark_injective s <| (chosen_iff s _ _).mp <|
      (realization_equiv s b).symm.trans (e.trans (realization_equiv s c))
  · rintro rfl
    exact (realization_equiv s b).trans (realization_equiv s b).symm

variable (σ : ℂ ≃+* ℂ)

theorem fixed_vacuum (pu : IsPseudoUnitary (Space s σ)) :
    σ positiveVacuum = positiveVacuum := by
  let τ := Hilbert.conjugation false
  have h := (shape s).vacuum_sq_eq (coefficients s σ) (coefficients s τ)
    pu (orientedModel s false).pseudoUnitary
  have sq : σ positiveVacuum ^ 2 = positiveVacuum ^ 2 :=
    (congrArg (· ^ 2) (vacuum s σ).symm).trans (h.trans (congrArg (· ^ 2) (vacuum s τ)))
  have e : σ positiveVacuum ^ 2 + σ positiveVacuum = (4:ℂ)⁻¹ := (parameter_allowed s σ).1
  linear_combination e - sq - vacuum_square

theorem fixed_vacuum_iff : σ positiveVacuum = positiveVacuum ↔
    ∃! b, IsTensorEquivalent ℂ (orientedRealization s b).C (Space s σ) := by
  refine FusionTable.UnitaryRealization.recognition_iff (orientedRealization s)
    (fixed_vacuum s σ) (oriented_iff s) ?_
  intro h
  have pick : ∃ b, (choices s (positiveMark s b)).val = parameter s σ := by
    cases s
    · exact ⟨(),Prod.ext h.symm rfl⟩
    have eq : σ Complex.I ^ 2 = Complex.I ^ 2 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact ⟨false,Prod.ext h.symm e.symm⟩
    · exact ⟨true,Prod.ext h.symm e.symm⟩
  obtain ⟨b,hb⟩ := pick
  exact ⟨b,(realization_equiv s b).trans
    ((tensor_iff s _ _).mpr ((parameter_choice s _).trans hb))⟩

theorem unitary_iff : Nonempty (UnitaryModel (Space s σ)) ↔ σ positiveVacuum = positiveVacuum :=
  FusionTable.UnitaryRealization.unitary_iff (orientedRealization s)
    (fixed_vacuum s σ) (fixed_vacuum_iff s σ)

theorem unitaryModel_iff :
    Nonempty (UnitaryModel (Space s σ)) ↔ IsPseudoUnitary (Space s σ) :=
  UnitaryModel.iff_of_pseudoUnitary ((unitary_iff s σ).mpr ∘ fixed_vacuum s σ)

theorem pseudoUnitary_iff :
    IsPseudoUnitary (Space s σ) ↔ σ positiveVacuum = positiveVacuum :=
  (unitaryModel_iff s σ).symm.trans (unitary_iff s σ)

theorem chosen_unitary_iff (b : Marks s) :
    Nonempty (UnitaryModel (representative s b).C) ↔ vacuumBit s b = false := by
  refine (unitary_iff s (automorphism s b)).trans ?_
  have h : automorphism s b positiveVacuum = (vacua (vacuumBit s b)).val := by
    have e := congrArg Prod.fst (parameter_choice s b)
    cases s <;> exact e
  rw [h]
  cases vacuumBit s b
  · exact iff_of_true rfl rfl
  · exact iff_of_false vacuum_distinct.symm (by decide)

end Galois
end CatLib.NearGroupFour
