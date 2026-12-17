/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:00:04 +08:00
-/
import CatLib.Modular.WZW.Double
import CatLib.Modular.WZW.GlobalDimension
import CatLib.Modular.WZW.Reduction

open CatLib.WZW

example (k : ℕ) (a : Weight .E₈ k) :
    0 < (DynkinType.E₈.normalizedS k (Weight.vacuum _ _) a).re := by
  rw [DynkinType.normalizedS_vacuum, Complex.ofReal_re]
  exact DynkinType.vacuumEntry_pos _ _ _

example (t : DynkinType) (k : ℕ) (a : Weight t k) :
    t.character k a.val (Weight.vacuum t k) = (a.qdim : ℂ) :=
  t.character_qdim k a

#print axioms CatLib.LieTheory.WeylDenominator.identity
#print axioms CatLib.LieTheory.WeylDenominator.exponential
#print axioms DynkinType.normalizedS_vacuum
#print axioms DynkinType.normalizedS_qdim
#print axioms DynkinType.normalizedS_double
#print axioms DynkinType.globalDimension_mul
