/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:14:54 +08:00
-/
import CatLib.Classification.RankFive.Lpr24.Classification

/-! # Regression checks for the two LPR24 tensor classes -/

noncomputable section
open CatLib CatLib.RankFive.Lpr24 CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

example : Nat.card (Quotient tensorRel) = 2 := card_tensor

example : ∃ P : TensorModel, invariant.tensorInvariant P = Complex.I :=
  (tensor_classification.exists_iff _).mp Complex.I_sq

example : ∃ P : TensorModel, invariant.tensorInvariant P = -Complex.I :=
  (tensor_classification.exists_iff _).mp (by simp [Complex.I_sq])

example : ¬ tensorRel.r realization (realization.conjugate starRingAut) :=
  two_models.1

example (P Q : TensorModel) : tensorRel.r P Q ↔
    P.identification.BasedEquivalent Q.identification :=
  invariant.tensor_iff_based P Q

example (P : Data) : diagonal P.F 4 = diagonal P.F 3 ∧ diagonal P.F 3 ^ 2 = -1 :=
  ⟨diagonal_eq P,diagonal_sq P⟩

example : ∃ E : CatLib.RankFive.Lpr24.Category ≌ CatLib.RankFive.Lpr24.Category,
    E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
    Nonempty (E.functor.obj (labels 3).rep ≅ (labels 4).rep) := by
  obtain ⟨E,l,m,h⟩ := exchange labels table
  exact ⟨E,l,m,by simpa using h 3⟩

#print axioms CatLib.RankFive.Lpr24.tensor_classification
#print axioms CatLib.RankFive.Lpr24.card_tensor
#print axioms CatLib.RankFive.Lpr24.unitarizable
#print axioms CatLib.RankFive.Lpr24.exchange
#print axioms CatLib.RankFive.Lpr24.distinct_repS4
