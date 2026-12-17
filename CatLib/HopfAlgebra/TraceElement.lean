/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:54:50 +08:00
-/
module

public import CatLib.HopfAlgebra.RegularCharacter
public import CatLib.HopfAlgebra.SemisimpleFourth

/-! # Nonvanishing of the dimension in arbitrary characteristic

Passman–Quinn, *Involutory Hopf algebras*, Theorem 7, first assertion.
The regular character of the dual determines a trace element t of H.
Left multiplication by t commutes with S², and multiplying S² by this
operator preserves its nonzero trace. If the dimension vanished, the
operator would have square zero. This proves the dimension clause of
EGNO 9.16.2 directly, without a lifting hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing
open Module Coalgebra HopfAlgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
local notation "S" => antipode k (A := H)
attribute [local instance] dualHopfAlgebra

private local instance : FiniteDimensional k (D) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm

/-- The element of H representing the trace of left multiplication on its dual. -/
def traceElement : H := (bidual k H).symm (regularCharacter k (D))

theorem eval_traceElement (f : D) :
    f.ofConv (traceElement k H) = LinearMap.trace k (D) (LinearMap.mulLeft k f) := by
  rw [← bidual_apply, traceElement, LinearEquiv.apply_symm_apply, regularCharacter_apply]

theorem traceElement_sq : traceElement k H ^ 2 = (finrank k H : k) • traceElement k H := by
  apply (bidual k H).injective
  rw [pow_two, bidual_mul, map_smul, traceElement, LinearEquiv.apply_symm_apply]
  have h := regularCharacter_sq k (D)
  rw [pow_two, (WithConv.linearEquiv k (Dual k H)).finrank_eq, Subspace.dual_finrank_eq] at h
  exact h

theorem antipode_sq_traceElement :
    antipode k (antipode k (traceElement k H)) = traceElement k H := by
  apply (bidual k H).injective
  apply ofConv_injective
  apply LinearMap.ext
  intro f
  change (antipode k (antipode k f)).ofConv (traceElement k H) = f.ofConv (traceElement k H)
  rw [eval_traceElement, eval_traceElement]
  exact regularCharacter_antipode_sq k (D) f

local notation "T" => LinearMap.mulLeft k (traceElement k H)

theorem commute_traceElement_antipode_sq : Commute (T) ((S) ^ 2) := by
  apply LinearMap.ext
  intro x
  change traceElement k H * antipode k (antipode k x) =
    antipode k (antipode k (traceElement k H * x))
  rw [antipode_mul_antidistrib, antipode_mul_antidistrib, antipode_sq_traceElement]

theorem mulLeft_traceElement_sq : (T) ^ 2 = (finrank k H : k) • (T) := by
  apply LinearMap.ext
  intro x
  change traceElement k H * (traceElement k H * x) = (finrank k H : k) • (traceElement k H * x)
  rw [← mul_assoc, ← pow_two, traceElement_sq, smul_mul_assoc]

/-- A dual integral has the same value at t as at the unit: its left
multiplication is a rank-one map with trace the augmentation. -/
theorem integral_traceElement [IsSemisimpleRing (D)] {L : D}
    (hL : L ∈ leftIntegrals (dualCounit k H)) : L.ofConv (traceElement k H) = L.ofConv 1 := by
  let coun := Bialgebra.counitAlgHom k (D)
  have hr : L ∈ rightIntegrals coun := (hasCoincidentIntegrals_of_isSemisimpleRing coun).le hL
  have eq : LinearMap.mulLeft k L = coun.toLinearMap.smulRight L := LinearMap.ext fun x => hr x
  rw [eval_traceElement, eq, LinearMap.trace_smulRight]
  rfl

/-- The trace identity in Passman–Quinn, Theorem 7. -/
theorem trace_mulLeft_traceElement [IsSemisimpleRing (D)] :
    LinearMap.trace k H ((T) * (S) ^ 2) = LinearMap.trace k H ((S) ^ 2) := by
  obtain ⟨I,hI,L,hL,norm⟩ := exists_normalized_pair k H
  let r := ℛ k I
  have eq := trace_comp_antipode k H hI hL r ((T) ∘ₗ (S))
  rw [norm,one_mul] at eq
  change LinearMap.trace k H ((T) * (S) ^ 2) =
    ∑ i ∈ r.index, L.ofConv (traceElement k H * antipode k (r.left i) * r.right i) at eq
  simp only [mul_assoc, ← map_sum, ← Finset.mul_sum, sum_antipode_mul_eq_smul, mul_smul_comm,
    mul_one, map_smul, smul_eq_mul] at eq
  rw [eq, integral_traceElement k H hL, trace_antipode_sq k H hI hL norm]

/-- EGNO 9.16.2, the dimension conclusion over every field. -/
theorem finrank_ne_zero_of_semisimple_pair [IsSemisimpleRing H] (co : IsCosemisimpleCoalgebra k H) :
    (finrank k H : k) ≠ 0 := by
  have nz := (larson_radford k H).mp ⟨inferInstance, co⟩
  let := ((semisimple_iff_trace_antipode_sq_ne_zero k H).mpr nz).2
  intro zero
  have nil : IsNilpotent ((T) * (S) ^ 2) :=
    ⟨2, by rw [(commute_traceElement_antipode_sq k H).mul_pow, mulLeft_traceElement_sq,
      zero, zero_smul, zero_mul]⟩
  rw [← trace_mulLeft_traceElement k H] at nz
  exact nz (LinearMap.isNilpotent_trace_of_isNilpotent nil).eq_zero

end CatLib.IntegralPairing
