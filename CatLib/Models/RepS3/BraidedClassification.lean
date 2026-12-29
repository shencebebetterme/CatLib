/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:03:02 +08:00
-/
module

public import CatLib.Models.RepS3.TensorClassification
public import CatLib.FusionCategory.FSymbol.Restrict
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided S₃ fusion categories

The reverse braiding forces the underlying tensor phase to be one.
The eigenvalue of the crossing on the plane inside its own square is
independent of the trivalent bases and determines the entire braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory TensorCategory FSymbol Symbols
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [BraidedCategory D]

namespace Presentation
variable (P : Presentation C)

theorem braid :
    P.parameter = trivial ∧ P.basis.rSymbol 2 2 2 ^ 3 = 1 ∧
      P.basis.rSymbol = exchange (P.basis.rSymbol 2 2 2) := by
  have h := P.basis.rSymbol_hexagon
  have h' := P.basis.rSymbolInv_hexagon
  rw [P.assoc] at h h'
  obtain ⟨e,f⟩ := braidedForm P.parameter.property h h' P.basis.isInverseBraiding
    (fun _ _ _ t => P.basis.rSymbol_eq_zero t) P.unital.rSymbol_left P.unital.rSymbol_right
  exact ⟨Subtype.ext e,f⟩

def exchangeParameter : Phase := ⟨_,P.braid.2.1⟩

theorem crossings : P.basis.rSymbol = exchange P.exchangeParameter := P.braid.2.2

/-- Equality of the eigenvalues gives equality of both tables, hence an
actual linear braided equivalence on the chosen objects. -/
theorem braided_iff (Q : Presentation D) :
    Nonempty (LinearBraidedEquivalence ℂ C D) ↔ P.exchangeParameter = Q.exchangeParameter := by
  constructor
  · rintro ⟨E⟩
    exact Subtype.ext (P.basis.rSymbol_square Q.basis E.equiv.functor
      (fun i => (P.map Q E.equiv i).some) 2 2)
  · intro e
    have hf : P.basis.fSymbol = Q.basis.fSymbol := by rw [P.assoc,Q.assoc,P.braid.1,Q.braid.1]
    have hr : P.basis.rSymbol = Q.basis.rSymbol := by rw [P.crossings,Q.crossings,e]
    obtain ⟨F,b,a,l,i,_⟩ := exists_braided_equivalence P.basis Q.basis hf hr
      P.unital Q.unital P.generates Q.generates
    exact ⟨{ equiv := F.asEquivalence, braided := b, additive := a, linear := l }⟩

end Presentation

def braidedMarking (r : Phase) : Marking (BraidedModel r) :=
  (BraidedModel.presentation r).marking

@[simp] theorem BraidedModel.exchangeParameter (r : Phase) :
    (presentation r).exchangeParameter = r := by
  apply Subtype.ext
  change (basis r).rSymbol 2 2 2 = (r : ℂ)
  rw [crossings,exchange_phase]

/-- The three representatives are pairwise inequivalent. -/
theorem braided_iff (r s : Phase) :
    Nonempty (LinearBraidedEquivalence ℂ (BraidedModel r) (BraidedModel s)) ↔ r = s := by
  rw [(BraidedModel.presentation r).braided_iff (BraidedModel.presentation s),
    BraidedModel.exchangeParameter, BraidedModel.exchangeParameter]

namespace Marking
variable (Q : Marking C)

/-- The braided and tensor parameters need not coincide. In fact, only
one tensor class admits any braiding. -/
theorem untwisted : Q.parameter = trivial := Q.presentation.braid.1

def exchangeParameter : Phase := Q.presentation.exchangeParameter

theorem braided_iff_parameter (R : Marking D) :
    Nonempty (LinearBraidedEquivalence ℂ C D) ↔ Q.exchangeParameter = R.exchangeParameter :=
  Q.presentation.braided_iff R.presentation

theorem braided_iff (r : Phase) :
    Nonempty (LinearBraidedEquivalence ℂ C (BraidedModel r)) ↔ Q.exchangeParameter = r := by
  rw [Q.presentation.braided_iff (BraidedModel.presentation r), BraidedModel.exchangeParameter]
  rfl

theorem braided : Nonempty (LinearBraidedEquivalence ℂ C (BraidedModel Q.exchangeParameter)) :=
  (Q.braided_iff _).mpr rfl

include Q in
theorem existsUnique_braided :
    ∃! r : Phase, Nonempty (LinearBraidedEquivalence ℂ C (BraidedModel r)) :=
  ⟨Q.exchangeParameter,Q.braided,fun r h => ((Q.braided_iff r).mp h).symm⟩

end Marking

@[simp] theorem exchangeParameter_braidedMarking (r : Phase) :
    (braidedMarking r).exchangeParameter = r :=
  ((braidedMarking r).braided_iff r).mp ((braided_iff r r).mpr rfl)

end CatLib.RepS3
