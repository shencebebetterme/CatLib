/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:47:52 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairingTrace
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! # Scalar extension in the Larson–Radford theorem

A normalized left integral stays normalized over every field extension, so the
Hopf algebra remains semisimple. The trace of the squared antipode also commutes
with scalar extension. This reduces the characteristic-zero proof in EGNO
8.9.11 to the nonvanishing of that trace over an algebraically closed field.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing

open HopfAlgebra
open scoped TensorProduct
variable (k K H : Type*) [Field k] [Field K] [Algebra k K] [Ring H] [HopfAlgebra k H]
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "εK" => Bialgebra.counitAlgHom K (K ⊗[k] H)

/-- Left integrals extend along any field extension. -/
theorem leftIntegral_baseChange {t : H} (ht : t ∈ leftIntegrals ε) :
    1 ⊗ₜ[k] t ∈ leftIntegrals εK := by
  intro y
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp [add_mul, add_smul, hx, hy]
  | tmul a x =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ht x]
    change a ⊗ₜ[k] ((ε x) • t) = ((ε x) • a) • (1 ⊗ₜ[k] t)
    rw [← TensorProduct.smul_tmul]
    simp [TensorProduct.smul_tmul']

variable [FiniteDimensional k H]

/-- The Hopf version of Maschke's theorem is stable under arbitrary field
extension, including purely inseparable extensions. -/
theorem isSemisimpleRing_baseChange [IsSemisimpleRing H] : IsSemisimpleRing (K ⊗[k] H) := by
  obtain ⟨t, ht, hn⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing ε
  have norm : εK (1 ⊗ₜ[k] t) = 1 := by
    change (ε t) • (1 : K) = 1
    rw [hn, one_smul]
  have nz : (1 : K) ⊗ₜ[k] t ≠ 0 := fun hz => by simp [hz] at norm
  exact ((QuasiBialgebra.ofBialgebra_isQuasiHopf K (K ⊗[k] H)).semisimple_iff_counit_ne_zero
    (leftIntegral_baseChange k K H ht) nz).mpr (show εK (1 ⊗ₜ[k] t) ≠ 0 by rw [norm]; exact one_ne_zero)

/-- Base change preserves the trace used in the Larson–Radford criterion. -/
theorem trace_antipode_sq_baseChange :
    LinearMap.trace K (K ⊗[k] H) (antipode K ^ 2) =
      algebraMap k K (LinearMap.trace k H (antipode k ^ 2)) := by
  rw [← LinearMap.trace_baseChange]
  congr 1
  ext x
  simp [pow_two, TensorProduct.antipode_def]

/-- To deduce cosemisimplicity it suffices to prove trace nonvanishing for
the semisimple Hopf algebra obtained over the algebraic closure. -/
theorem cosemisimple_of_algClosure_trace [IsSemisimpleRing H]
    (h : IsSemisimpleRing (AlgebraicClosure k ⊗[k] H) →
      LinearMap.trace (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)
        (antipode (AlgebraicClosure k) ^ 2) ≠ 0) : IsCosemisimpleCoalgebra k H := by
  apply ((larson_radford k H).mpr ?_).2
  intro hz
  apply h (isSemisimpleRing_baseChange k (AlgebraicClosure k) H)
  rw [trace_antipode_sq_baseChange, hz, map_zero]

end CatLib.IntegralPairing
