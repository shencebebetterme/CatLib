/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:24:46 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.SmallDimensionLower
import CatLib.HopfAlgebra.Quantum.SmallDimensionOne
import CatLib.HopfAlgebra.Quantum.Cartan.FrobeniusOrder

open CatLib.QuantumGroup CartanDatum Lusztig

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] {C : CartanDatum I}
    {q : kˣ} {l : ℕ} (hc : C.IsFiniteType) (hn : C.IsNormalized)
    (odd : Odd l) (hl : 1 < l) (hg : C.HasFactorG2 → ¬ 3 ∣ l) (hq : IsPrimitiveRoot q l)

include hc hn odd hl hg hq

example : Module.finrank k (smallToralPart (frobeniusDatum hc hn odd hl hg hq) l) =
    l ^ Fintype.card I :=
  finrank_smallToralPart _ (hc.primitive_param hn odd hg hq) (by omega)

example : (↑(l ^ (3 * Fintype.card I)) : Cardinal) ≤
    Module.rank k (reducedSmall (frobeniusDatum hc hn odd hl hg hq) l) :=
  rank_reducedSmall_lower _ odd hl (hc.primitive_param hn odd hg hq)

#print axioms smallTriMul_surjective
#print axioms finrank_reducedSmall_le
#print axioms vermaCoefficient_integral
#print axioms exists_vermaCoefficient_full
#print axioms exists_reducedOneVermaCoefficient
#print axioms vermaCoefficient_descends
#print axioms smallTorusWord_independent
#print axioms finrank_smallToralPart
#print axioms independent_insert_powers
#print axioms independent_simplePowers
#print axioms rank_reducedSmall_lower
#print axioms finrank_reducedSmall_lower
