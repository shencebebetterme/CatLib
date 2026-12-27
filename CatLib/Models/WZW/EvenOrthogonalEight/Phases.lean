/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:16:38 +08:00
-/
module

public import CatLib.Modular.WZW.Twist

@[expose] public section

/-! # The three nontrivial twists of W(so₈,1) -/

namespace CatLib.WZW.EvenOrthogonalEight

abbrev typeD := DynkinType.D 4 (by decide)
abbrev Label := Weight typeD 1

theorem card : Fintype.card Label = 4 := by decide +kernel

/-- The vector and the two half-spin weights have the same Casimir. -/
theorem casimir (a : Label) (h : a ≠ Weight.vacuum typeD 1) : a.casimir = 7 := by
  have cases : a.val = ![1,0,0,0] ∨ a.val = ![0,0,1,0] ∨ a.val = ![0,0,0,1] :=
    (show ∀ i : Label, i ≠ Weight.vacuum typeD 1 →
      i.val = ![1,0,0,0] ∨ i.val = ![0,0,1,0] ∨ i.val = ![0,0,0,1] by decide +kernel) a h
  have v₀ := a.vector_system 0
  have v₁ := a.vector_system 1
  have v₂ := a.vector_system 2
  have v₃ := a.vector_system 3
  rw [Weight.casimir_eq_sum]
  rcases cases with e | e | e <;>
    norm_num [e,typeD,DynkinType.rank, Fin.sum_univ_four, DynkinType.corootScale, DynkinType.d,
      DynkinType.lacing, DynkinType.cartan, CartanMatrix.D, Matrix.of_apply] at v₀ v₁ v₂ v₃ ⊢ <;>
    linarith

theorem twist (a : Label) (h : a ≠ Weight.vacuum typeD 1) : a.twist = -1 := by
  rw [Weight.twist, casimir a h, show typeD.dualCoxeter = 6 by decide]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

end CatLib.WZW.EvenOrthogonalEight
