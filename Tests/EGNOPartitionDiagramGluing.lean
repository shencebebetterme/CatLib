/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:18:31 +08:00
-/
import CatLib.RepresentationTheory.PartitionDiagram.Gluing

open CatLib.PartitionDiagram

example {r m s n : ℕ} (P : Setoid (Fin r ⊕ Fin m)) (Q : Setoid (Fin m ⊕ Fin s)) :
    matrix (Fin n) ℤ P * matrix (Fin n) ℤ Q =
      (n : ℤ) ^ loops P Q • matrix (Fin n) ℤ (compose P Q) := by
  simpa using matrix_mul P Q (Fin n) ℤ

#print axioms card_extensions
#print axioms middleEquiv
#print axioms matrix_mul
