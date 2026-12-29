/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:40:05 +08:00
-/
module

import CatLib.Models.SlTwo.QuantumAdjunction

/-! # The distinguished evaluation on the fundamental module -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory CatLib.SlTwo CatLib.QuantumSL2

variable {ℓ : ℕ} {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))
    [TensorStable (Tilting.qtrace q).relation] (pos : 0 < ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2)))

include hq in
example :
    let X := (SU2.data ℓ).spinHalf pos
    let Y := (Tilting.project q).obj (Tilting.standard q)
    letI := (SU2.data ℓ).spinHalfPairing pos
    letI := Weyl.standardPairing (Weyl.not_self_inverse h) (Weyl.qint_ne_zero h (m := 2) (by omega))
    letI := mapExactPairing (Tilting.project q) (Tilting.standard q) (Tilting.standard q)
    ∃ E : SU2 ℓ ≌ Tilting.Quotient q, E.functor.Linear ℂ ∧
      (∀ i, Nonempty (E.functor.obj (SU2.line ℓ i) ≅ Weyl.simpleObject h i)) ∧
      ∃ T : E.functor ⋙ tensorRight Y ≅ tensorRight X ⋙ E.functor, ∀ Z,
        T.hom.app Z ▷ Y ≫ T.hom.app (Z ⊗ X) ≫
          E.functor.map ((tensorRightAdjunction X X).counit.app Z) =
            (tensorRightAdjunction Y Y).counit.app (E.functor.obj Z) :=
  Weyl.equivalence_of_standard h pos hq

#print axioms Weyl.equivalence_of_standard
#print axioms Weyl.quantumInteger_two
#print axioms tensorRightAdjunction_loop
