/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:00:47 +08:00
-/
module

import CatLib.Models.VerlindeTwo.QuantumRecoupling

open CatLib CategoryTheory CatLib.VerlindeTwo

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)

example [IsAlgClosed k] {C : Type*} [Category.{0} C]
    [FusionCategory k C] {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^2 : ℕ) : ℝ)) :
    IsPointedTensorCategory (C := C) ∨
      (p = 2 ∧ ∃ (r : k) (hr : IsPrimitiveRoot r 8) (E : C ≌ Reduced hr),
        Nonempty E.functor.Monoidal ∧ E.functor.Linear k) :=
  VerlindeTwo.prime_square hp dim

#print axioms VerlindeTwo.relations
#print axioms VerlindeTwo.representation_gen
#print axioms VerlindeTwo.tensorRepresentation_gen
#print axioms VerlindeTwo.retract
#print axioms VerlindeTwo.inc_linear
#print axioms VerlindeTwo.proj_linear
#print axioms VerlindeTwo.schur
#print axioms VerlindeTwo.disjoint
#print axioms VerlindeTwo.quantumDimension_ne_zero
#print axioms VerlindeTwo.orthogonal
#print axioms VerlindeTwo.different_outputs
#print axioms VerlindeTwo.path_intertwines
#print axioms VerlindeTwo.path_highest
#print axioms VerlindeTwo.path_scalar
#print axioms VerlindeTwo.overlap_eq
#print axioms VerlindeTwo.quantumRecoupling_eq
#print axioms VerlindeTwo.recoupling_on_modules
#print axioms VerlindeTwo.prime_square
