/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:37:20 +08:00
-/
import CatLib.FusionCategory.Dimension.Cauchy

/-! # Cauchy divisibility without an ambient braiding or a chosen center ribbon -/

open CategoryTheory CatLib
attribute [local instance] FusionCenter.centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C) (hs : p.IsSpherical)

example {q : ℕ} (hq : q.Prime) {K : Type*} [Field K] [CharP K q]
    (f : integralClosure ℤ ℂ →+* K) :
    letI := FusionCategory.center ℂ C
    letI : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass (Center C))
    f (sphericalDimensionInteger p) ≠ 0 ↔ q.Coprime (frobeniusSchurExponent p hs) := by
  let := FusionCategory.center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  exact (not_congr (categoricalCauchy_reduction p hs f hq)).trans hq.coprime_iff_not_dvd.symm

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

example (P : Ideal (cyclotomicIntegers (frobeniusSchurExponent p hs))) [P.IsPrime]
    (h : cyclotomicDimension p hs ∈ P) :
    (frobeniusSchurExponent p hs : cyclotomicIntegers (frobeniusSchurExponent p hs)) ∈ P :=
  (categoricalCauchy_cyclotomic p hs P).mp h

#print axioms eq_of_braid_of_scalar_reduction
#print axioms CongruenceProjection.CongruenceMatrices.scale_eq_zero
#print axioms sphericalDimension_eq_zero_of_dvd_exponent
#print axioms prime_order_trace_reduction
#print axioms regular_power_vacuum
#print axioms regularIndicator_reduction
#print axioms regularIndicator_galois_ratio
#print axioms regularIndicator_isUnit
#print axioms categoricalCauchy_reduction
#print axioms categoricalCauchy
#print axioms categoricalCauchy_cyclotomic
