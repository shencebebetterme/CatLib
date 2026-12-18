/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:31:34 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairingTrace

/-! # Sweedler powers and the Kashina–Montgomery–Ng trace -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open Coalgebra WithConv HopfAlgebra
open scoped RingTheory.LinearMap

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

/-- Convolution powers of the identity. -/
def power (n : ℕ) : Module.End k H :=
  (toConv (LinearMap.id : H →ₗ[k] H) ^ n).ofConv

theorem power_succ (n : ℕ) {h : H} {ι : Type*} (r : Coalgebra.Repr k h ι) :
    power k H (n+1) h = ∑ i ∈ r.index, power k H n (r.left i) * r.right i := by
  unfold power
  rw [pow_succ, r.convMul_apply]
  rfl

theorem power_succ' (n : ℕ) {h : H} {ι : Type*} (r : Coalgebra.Repr k h ι) :
    power k H (n+1) h = ∑ i ∈ r.index, r.left i * power k H n (r.right i) := by
  unfold power
  rw [pow_succ', r.convMul_apply]
  rfl

@[simp] theorem power_one : power k H 1 = LinearMap.id := by simp [power]

variable [FiniteDimensional k H]

/-- Degree n+1 in the convention of Kashina, Montgomery and Ng. -/
def traceIndicator (n : ℕ) : k :=
  LinearMap.trace k H (antipode k ∘ₗ power k H n)

/-- The integral formula (6.2), with both integrals left invariant. -/
theorem traceIndicator_eq {t : H} {l : WithConv (H →ₗ[k] k)}
    (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    (hl : l ∈ leftIntegrals (IntegralPairing.dualCounit k H))
    (pair : l.ofConv t = 1) (n : ℕ) :
    traceIndicator k H n = l.ofConv (power k H (n+1) t) := by
  have e := IntegralPairing.trace_comp_antipode k H ht hl (ℛ k t) (power k H n)
  rw [pair, one_mul, ← map_sum, ← power_succ] at e
  exact (LinearMap.trace_mul_comm k (antipode k) (power k H n)).trans e

end CatLib.HopfIndicator
