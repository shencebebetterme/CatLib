/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:54:38 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.SteinbergTheorem

open CatLib.QuantumGroup CartanDatum Lusztig

variable {k I : Type*} [Field k] [Fintype I] {C : CartanDatum I}
    {q : kˣ} {l : ℕ} (hc : C.IsFiniteType) (hn : C.IsNormalized)
    (odd : Odd l) (hl : 1 < l) (hq : IsPrimitiveRoot q l)

include hc hn odd hq in
example (h : ¬ C.HasFactorG2) (i : I) : IsPrimitiveRoot (q ^ C.d i) l :=
  hc.primitive_param hn odd (fun e => (h e).elim) hq i

variable [CharZero k]
include hc hn odd hl hq in
example (hg : C.HasFactorG2 → ¬ 3 ∣ l) :
    Function.Surjective (frobeniusProjection (frobeniusDatum hc hn odd hl hg hq) odd hl
      (hc.primitive_param hn odd hg hq)) :=
  (small_normal_and_kernel hc hn odd hl hg hq).2.2.1

#print axioms IsFiniteType.coprime_d
#print axioms small_normal_and_kernel
#print axioms GradedHighest.small_irreducible
#print axioms GradedHighest.steinberg_irreducible
#print axioms GradedHighest.torus_period

variable [DecidableEq I]
include hc hn odd hl hq in
example (hg : C.HasFactorG2 → ¬ 3 ∣ l) :
    Function.Surjective (quantumFrobenius hc hn odd hl hg hq) :=
  (quantumFrobenius_exact hc hn odd hl hg hq).2.2.1

#print axioms serreComparison_bijective
#print axioms quantumFrobenius_torus
#print axioms quantumFrobenius_dp
#print axioms quantumFrobenius_exact
#print axioms CatLib.QuantumGroup.CartanDatum.steinberg
#print axioms CatLib.QuantumGroup.CartanDatum.exists_simple_serreHighest
#print axioms CatLib.QuantumGroup.CartanDatum.steinberg_tensor_product
#print axioms CatLib.QuantumGroup.CartanDatum.steinberg_of_irreducible
