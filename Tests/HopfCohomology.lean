/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:47:21 +08:00
-/
module

import CatLib.HopfAlgebra.Cohomology.Taft
import Mathlib.Algebra.Field.ZMod

/-! # Hopf cohomology on both sides of the semisimple case -/

open CategoryTheory CategoryTheory.Abelian CatLib CatLib.HopfCohomology
open scoped ModuleCat

noncomputable section
universe u
variable (k H : Type u) [Field k] [Ring H]

example [Bialgebra k H] (M : ModuleCat.{u} H) (i j : ℕ)
    (a : Ext (trivial k H) (trivial k H) i) (v : Ext M M j) :
    extAction k M (YonedaAlgebra.of i a) * YonedaAlgebra.of j v =
      (-1 : k) ^ (i*j) • (YonedaAlgebra.of j v * extAction k M (YonedaAlgebra.of i a)) :=
  extAction_mul_of k M a v

example [CharZero k] [HopfAlgebra k H] [FiniteDimensional k H] [Coalgebra.IsCocomm k H] :
    Algebra.FiniteType k (CohomologyAlgebra k H) :=
  (of_cocomm_charZero k H).finiteType

example (p : ℕ) [Fact p.Prime] :
    Algebra.FiniteType (ZMod p) (CohomologyAlgebra (ZMod p)
      (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p)))) :=
  (of_cyclic (ZMod p) (Multiplicative (ZMod p))).finiteType

example [HopfAlgebra k H] {n : ℕ} {q : k}
    (T : TaftGenerators (Bialgebra.counitAlgHom k H) n q)
    (M : ModuleCat.{u} H) [FiniteDimensional k M] :
    ∃ (m : ℕ) (g : Fin m → YonedaAlgebra M), ∀ x : YonedaAlgebra M,
      ∃ a : Fin m → CohomologyAlgebra k H, x = ∑ i, extAction k M (a i) * g i :=
  (of_taft T).exists_generators M

#print axioms CatLib.YonedaAlgebra.interchange
#print axioms CatLib.HopfCohomology.extAction_mul_of
#print axioms CatLib.HopfCohomology.graded_commutative
#print axioms CatLib.HopfCohomology.of_cocomm_charZero
#print axioms CatLib.HopfCohomology.of_cyclic
#print axioms CatLib.HopfCohomology.of_taft
