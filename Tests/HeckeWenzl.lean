/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:21:00 +08:00
-/
import CatLib.BraidGroup.Hecke.Wenzl.Positivity

open CatLib CatLib.HeckeAlgebra CatLib.HeckeAlgebra.Wenzl
open scoped ComplexOrder

variable {k l : ℕ} [NeZero l] (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)

example : 0 < eta 5 2 := eta_pos (by decide) (by decide)

example : IsMarkovTrace (root l) (limitTrace hl hk hkl) :=
  (limitTrace_markov hl hk hkl).1

example (y : Limit ℂ (root l - 1) (root l)) :
    letI := limitStarRing (root l) (one_add_root_ne_zero hl) (Or.inr root_mul_conj)
    0 ≤ limitTrace hl hk hkl (star y * y) :=
  limit_trace_nonneg hl hk hkl y

include hk hkl in
example {m n : ℕ} (hmn : m ≤ n) (x : HeckeAlgebra ℂ (root l - 1) (root l) m) :
    rep hl k n (incl _ _ hmn x) = 0 ↔ rep hl k m x = 0 :=
  rep_incl_eq_zero_iff hl hk hkl hmn x

#print axioms CatLib.HeckeAlgebra.markovTrace_positive_of_root
