/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:05:17 +08:00
-/
import CatLib.HopfAlgebra.Quantum.Affine.Character.ScreeningSubring
import CatLib.HopfAlgebra.Quantum.Affine.Character.Theorems.Algorithm
import CatLib.HopfAlgebra.Quantum.Affine.Character.Theorems.Fundamental

open CatLib.QuantumGroup CatLib.QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)

include hfin hq

example (M N : TypeOneModule C q) :
    RepGroup.of C q M = RepGroup.of C q N ↔ qCharacter C q M = qCharacter C q N := by
  rw [← (qCharacterEquiv hfin hq).injective.eq_iff, Subtype.ext_iff,
    qCharacterEquiv_of, qCharacterEquiv_of]

example (M N : TypeOneModule C q) (i : I) :
    screeningOperator C q i (qCharacter C q M * qCharacter C q N) = 0 := by
  rw [← qCharacterEquiv_of hfin hq, ← qCharacterEquiv_of hfin hq N]
  exact (qCharacterEquiv hfin hq (RepGroup.of C q M) *
    qCharacterEquiv hfin hq (RepGroup.of C q N)).property i

example (i : I) (a : ℂˣ) :
    ∃ (V : TypeOneModule C q), ∃ S k, IsKirillovReshetikhin C q V i 1 a ∧
      ReachesAlong C q (IsAProductBelow C q) (Finsupp.single (i, a) 1) S k ∧
      S.IsFinished ∧ ∀ m, (S.s m : ℤ) = (qCharacter C q V).coeff m := by
  obtain ⟨⟨V, hV⟩, hall⟩ := fundamentalModule_special C q hfin hq i a
  obtain ⟨hone, htop⟩ := hall V hV
  obtain ⟨-, -, ⟨S, k, hr, hf⟩, hc⟩ := algorithm_computes_qCharacter C q hfin hq V _
    hone (fun m hm hd => Classical.byContradiction fun e => htop m hm e hd)
  exact ⟨V, S, k, hV, hr, hf, hc S k hr hf⟩
