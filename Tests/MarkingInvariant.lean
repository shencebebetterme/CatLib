/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:51:14 +08:00
-/
module

import CatLib.FusionCategory.Grothendieck.MarkingTransport
import CatLib.FusionCategory.FSymbol.MarkedClassification
import CatLib.FusionCategory.FSymbol.Five.BinaryPhase

/-! # Recognition and lifting from a marked or unmarked invariant -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionTable
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}
    {I : Type*} {f : Realization.{u,v,w} k h → I} {valid : I → Prop}

example (c : ClassifiedBy (Realization.tensorSetoid k h) f valid) :
    ClassifiedBy (Realization.markedSetoid k h) f valid ↔
      ∀ P : Realization.{u,v,w} k h, Function.Surjective P.labelHom :=
  c.withMarkings_iff

example (c : ClassifiedBy (Realization.markedSetoid k h) f valid)
    (P : Realization.{u,v,w} k h) (σ : t.automorphisms) :
    (∃ A, P.labelHom A = σ) ↔ f (P.changeMarking σ) = f P :=
  c.mem_labelHom_range_iff P σ

example (c : ClassifiedBy (Realization.markedSetoid k h) f valid)
    (P Q : Realization.{u,v,w} k h) :
    TensorCategory.IsTensorEquivalent k P.C Q.C ↔ ∃ σ, f (P.changeMarking σ) = f Q :=
  (Realization.tensorSetoid_iff P Q).symm.trans (c.tensor_iff_changeMarking P Q)

example (P : Realization.{u,v} k h) (Q : Realization k h) (σ : t.automorphisms)
    (e : P.Carries Q σ) :
    P.labelHom.range = Q.labelHom.range.comap (MulAut.conj σ).toMonoidHom :=
  e.labelHom_range

example (P : Realization.{u,v} k h) (Q : Realization k h)
    (e : TensorCategory.IsTensorEquivalent k P.C Q.C) :
    Function.Surjective P.labelHom ↔ Function.Surjective Q.labelHom :=
  P.labelHom_surjective_iff_of_tensor Q e

example {s : FusionTable 5} {d} {law : s.Laws 0 d} {δ : ℂ}
    (B : FSymbol.Five.BinaryPhase law δ) (P : Realization.{u,v} ℂ law)
    (σ : s.automorphisms) : P.Carries P σ :=
  P.labelHom_surjective_iff.mp (B.labelHom_surjective P) σ

#print axioms CatLib.FusionTable.Realization.Carries.labelHom_range
#print axioms CatLib.FusionTable.Realization.card_fiber_eq_of_tensor
#print axioms CatLib.ClassifiedBy.withMarkings_iff
#print axioms CatLib.ClassifiedBy.mem_labelHom_range_iff
#print axioms CatLib.ClassifiedBy.tensor_iff_changeMarking
#print axioms CatLib.ClassifiedBy.markingFiberEquiv
#print axioms FSymbol.MarkedClassification.tensor_iff_reindex
#print axioms FSymbol.Five.BinaryPhase.marked_classification_of_opposite
