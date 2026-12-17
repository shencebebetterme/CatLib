/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:45:14 +08:00
-/
module

public import CatLib.HopfAlgebra.LarsonRadfordCriterion
public import CatLib.HopfAlgebra.Transport
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Involutivity from an integral Hopf model

This is the specialization argument in EGNO 9.16.2 and Etingof–Gelaki,
*On finite-dimensional semisimple and cosemisimple Hopf algebras in
positive characteristic*, Theorems 2.1 and 3.1.

The model can be over any characteristic-zero domain. Nonvanishing of
the special-fiber trace implies that the generic fiber is semisimple by
Larson–Radford. Its involutivity descends to the free integral model and
then specializes back to the original Hopf algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing
open HopfAlgebra Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

section
variable (R L : Type*) [CommRing R] [Ring L] [HopfAlgebra R L]
    (K : Type*) [CommRing K] [Algebra R K]

/-- Squaring the antipode commutes with arbitrary scalar extension. -/
theorem antipode_sq_scalar_extension :
    antipode K (A := K ⊗[R] L) ^ 2 = (antipode R (A := L) ^ 2).baseChange K := by
  ext x
  simp [pow_two, TensorProduct.antipode_def]

/-- Trace compatibility also holds when the scalar map is a quotient. -/
theorem trace_antipode_sq_scalar_extension [Module.Free R L] [Module.Finite R L] :
    LinearMap.trace K (K ⊗[R] L) (antipode K ^ 2) =
      algebraMap R K (LinearMap.trace R L (antipode R ^ 2)) := by
  rw [antipode_sq_scalar_extension, LinearMap.trace_baseChange]

/-- Involutivity descends along a faithful scalar extension of a flat module. -/
theorem antipode_sq_descend [Module.Flat R L] [FaithfulSMul R K]
    (h : antipode K (A := K ⊗[R] L) ^ 2 = 1) : antipode R (A := L) ^ 2 = 1 := by
  refine LinearMap.ext fun x => ?_
  apply Module.Flat.tensorProduct_mk_injective R L K
  simpa [pow_two, TensorProduct.antipode_def] using LinearMap.congr_fun h ((1 : K) ⊗ₜ[R] x)

variable [IsDomain R] [CharZero R] [Module.Free R L] [Module.Finite R L]

/-- No semisimplicity assumption is needed on the generic fiber. -/
theorem antipode_sq_of_integral_trace
    (nz : LinearMap.trace R L (antipode R ^ 2) ≠ 0) : antipode R (A := L) ^ 2 = 1 := by
  let F := FractionRing R
  have nonzero : LinearMap.trace F (F ⊗[R] L) (antipode F ^ 2) ≠ 0 := by
    rw [trace_antipode_sq_scalar_extension]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr nz
  let := ((larson_radford F (F ⊗[R] L)).mpr nonzero).1
  exact antipode_sq_descend R L F (antipode_sq_eq_one F (F ⊗[R] L))

end

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

omit [FiniteDimensional k H] in
/-- An isomorphism of Hopf algebras preserves the trace of S². -/
theorem trace_antipode_sq_equiv {A : Type*} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    (e : A ≃ₐc[k] H) :
    LinearMap.trace k H (antipode k ^ 2) = LinearMap.trace k A (antipode k ^ 2) := by
  have he : antipode k (A := H) ^ 2 = e.toLinearEquiv.conj (antipode k (A := A) ^ 2) := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    change antipode k (antipode k (e y)) = e (antipode k (antipode k (e.symm (e y))))
    rw [antipode_bialgEquiv, antipode_bialgEquiv, e.symm_apply_apply]
  rw [he, LinearMap.trace_conj']

/-- EGNO 9.16.2 for any semisimple and cosemisimple special fiber of
a finite free Hopf algebra over a characteristic-zero domain. -/
theorem antipode_sq_and_finrank_of_lift (R L : Type*) [CommRing R] [IsDomain R] [CharZero R]
    [Algebra R k] [Ring L] [HopfAlgebra R L] [Module.Free R L] [Module.Finite R L]
    (e : k ⊗[R] L ≃ₐc[k] H) [IsSemisimpleRing H] (co : IsCosemisimpleCoalgebra k H) :
    antipode k (A := H) ^ 2 = 1 ∧ (finrank k H : k) ≠ 0 := by
  have tr := (larson_radford k H).mp ⟨inferInstance, co⟩
  have nz : LinearMap.trace R L (antipode R ^ 2) ≠ 0 := by
    rw [trace_antipode_sq_equiv e, trace_antipode_sq_scalar_extension] at tr
    exact fun h => tr (by rw [h, map_zero])
  have h : antipode k (A := k ⊗[R] L) ^ 2 = 1 := by
    rw [antipode_sq_scalar_extension, antipode_sq_of_integral_trace R L nz]
    ext x
    simp
  have inv : antipode k (A := H) ^ 2 = 1 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y,rfl⟩ := e.surjective x
    change antipode k (antipode k (e y)) = e y
    rw [antipode_bialgEquiv, antipode_bialgEquiv]
    exact congrArg e (LinearMap.congr_fun h y)
  rw [inv, LinearMap.trace_one] at tr
  exact ⟨inv, tr⟩

end CatLib.IntegralPairing
