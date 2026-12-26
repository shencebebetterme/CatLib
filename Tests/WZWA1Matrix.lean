/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:54:31 +08:00
-/
import CatLib.Models.WZW.A1Matrix
import CatLib.Models.WZW.ADE

open CatLib.WZW

example (k : ℕ) (a : Weight (.A 1) k) :
    a.qdim = CatLib.SlTwo.qdim k (Weight.equivA1 k a) := a.qdim_A1

example (k : ℕ) (a b : Weight (.A 1) k) :
    (DynkinType.A 1).normalizedS k a b =
      (CatLib.SlTwo.sineMatrix k (Weight.equivA1 k a) (Weight.equivA1 k b) : ℂ) :=
  A1.normalizedS_A1 k a b

#print axioms Weight.qdim_A1
#print axioms A1.trace_line_qdim
#print axioms A1.normalizedS_A1
#print axioms A1.hopfLink_normalizedS

example : {Z | (DynkinType.A 1 Nat.one_pos).IsInvariant 28 Z}.ncard = 3 :=
  (A1.invariant_ncard 28).trans (by decide)

#print axioms A1.invariant_iff_ade
#print axioms A1.quantum_invariant_iff_ade
#print axioms A1.quantum_invariant_ncard
