/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:11:25 +08:00
-/
module

import CatLib.BraidGroup.Hecke.Seminormal.Specht

open CatLib CatLib.HeckeAlgebra.Seminormal

variable {k : Type*} [Field k] {q : k} (hq : IsGeneric q) (n : ℕ)
include hq

example : IsSemisimpleRing (HeckeAlgebra k (q - 1) q n) :=
  isSemisimpleRing hq n

example : Function.Bijective
    (SimpleFamily.action k (HeckeAlgebra k (q - 1) q n) (fun μ : YD n => Specht hq μ)) :=
  Specht.action_bijective hq n
