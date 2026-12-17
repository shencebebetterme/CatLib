/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:04:05 +08:00
-/
import CatLib.Modular.WZW.Balancing
import CatLib.Modular.WZW.TwistOrder

open CatLib.WZW

variable (t : DynkinType) (k : ℕ)

example (a : Weight t k) : IsOfFinOrder a.twist := by
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by positivity, t.twist_pow k a⟩

example (a b : Weight t k) :
    (∑ c, t.verlinde k a b c * c.twist * (c.qdim : ℂ)) =
      a.twist * t.normalizedS k a b * b.twist /
        t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) := by
  rw [eq_div_iff (t.normalizedS_vacuum_ne_zero k _), mul_comm, t.balancing]

#print axioms DynkinType.balancing
#print axioms DynkinType.twist_pow
#print axioms DynkinType.twistMatrix_pow
#print axioms DynkinType.inverseTwist_pow
