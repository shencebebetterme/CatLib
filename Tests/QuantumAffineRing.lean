/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:16:06 +08:00
-/
import CatLib.HopfAlgebra.Quantum.Affine.Character.RepresentationRing

open CatLib.QuantumGroup CatLib.QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)

include hfin hq

example (hind : C.IsIndecomposable) (M N T S : TypeOneModule C q)
    (h : IsTensorProduct C q M N T) (g : IsTensorProduct C q N M S) :
    RepGroup.of C q T = RepGroup.of C q S := by
  let := RepGroup.commRing hfin hq
  rw [RepGroup.of_tensor hfin hq hind M N T h, RepGroup.of_tensor hfin hq hind N M S g, mul_comm]

example : ∃ U : TypeOneModule C q, IsTrivialModule C q U ∧
    ∀ x : RepGroup C q, letI := RepGroup.commRing hfin hq
    RepGroup.of C q U * x = x := by
  let := RepGroup.commRing hfin hq
  obtain ⟨U, hu⟩ := exists_isTrivialModule (C := C) (q := q)
  exact ⟨U, hu, fun x => by rw [RepGroup.of_trivial hfin hq U hu, one_mul]⟩
