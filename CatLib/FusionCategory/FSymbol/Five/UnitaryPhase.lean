/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:12:49 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.BinaryPhase
public import CatLib.FusionCategory.Grothendieck.UnitaryRecognition

/-!
# Unitary representatives for both phases

If one of the two associator phases is realized in a unitary fusion
category, its complex conjugate realizes the other one. Every numbered
categorification therefore admits a linear tensor equivalence to a
unitary realization respecting the prescribed matching of simples.
-/

@[expose] public section
noncomputable section
namespace FSymbol.Five.BinaryPhase
open CategoryTheory CatLib
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

universe u v
variable {t : FusionTable 5} {d : Label → Label} {law : t.Laws 0 d}
  (B : BinaryPhase law) {X : Type*} [Category* X] [FusionCategory ℂ X]
  {Y : Type u} [Category.{v} Y] [UnitaryFusionCategory Y]
  (e : Label ≃ SimpleClass X) (he : categoryTable ℂ e = t)
  (f : Label ≃ SimpleClass Y) (hf : categoryTable ℂ f = t)

include B he hf

theorem unitarizable :
    ∃ (U : Type u) (_ : Category.{v} U) (_ : UnitaryFusionCategory U)
      (l : Label ≃ SimpleClass U), categoryTable ℂ l = t ∧
      ∃ E : X ≌ U, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
        ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (l i).rep) := by
  let R := FusionTable.Realization.ofTable ℂ law Y f hf
  rcases B.parameter_or_conjugate R e he with h|h
  · exact ⟨Y,_,_,f,hf,(B.tensor_marked_iff e he f hf).mpr h⟩
  · let l : Label ≃ SimpleClass (Unitary.Conjugate Y) := f
    have ht : categoryTable ℂ l = t := (R.conjugate starRingAut).table_eq
    exact ⟨Unitary.Conjugate Y,_,_,l,ht,(B.tensor_marked_iff e he l ht).mpr h⟩

omit he hf in
theorem unitaryModel (Q : FusionTable.UnitaryRealization law)
    (P : FusionTable.Realization ℂ law) : Nonempty (GradedHilbert.UnitaryModel P.C) := by
  rcases B.tensor_models Q.toRealization P.labels P.table_eq with a|a
  · exact GradedHilbert.UnitaryModel.of_tensor_equivalence (E := Q.C) a.symm
  · exact GradedHilbert.UnitaryModel.of_tensor_equivalence (E := Q.conjugate.C) a.symm

end FSymbol.Five.BinaryPhase
