/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:23:04 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairingFrobenius
public import CatLib.HopfAlgebra.QuasiRep.Maschke
public import CatLib.HopfAlgebra.QuasiRep.Hopf
public import CatLib.HopfAlgebra.Cosemisimple
public import Mathlib.LinearAlgebra.Trace

/-! # The Larson–Radford trace criterion (EGNO 7.18.10 and 8.20.17)

The dual bases of the integral pairing give a rank-one expansion for each
endomorphism. Applied to the square of the antipode this computes its trace
as the product of the two augmentation values. By §6.5 both factors are
nonzero exactly when the corresponding algebras are semisimple.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing

open Module Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
local notation "ε" => Bialgebra.counitAlgHom k H

variable {I : H} {L : WithConv (H →ₗ[k] k)} {ι : Type*}

/-- A scaled trace formula in which no inverse of the antipode appears. -/
theorem trace_comp_antipode (hI : I ∈ leftIntegrals ε)
    (hL : L ∈ leftIntegrals (dualCounit k H)) (r : Coalgebra.Repr k I ι)
    (A : Module.End k H) :
    L.ofConv I * LinearMap.trace k H (A ∘ₗ antipode k) =
      ∑ i ∈ r.index, L.ofConv (A (r.left i) * r.right i) := by
  have e : L.ofConv I • (A ∘ₗ antipode k) =
      ∑ i ∈ r.index, (form k H L (r.right i)).smulRight (A (r.left i)) := by
    refine LinearMap.ext fun x => ?_
    have h := congrArg A (integral_expansion k H hL hI r x)
    simp only [map_sum, map_smul] at h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, form_apply]
    exact h.symm
  rw [← smul_eq_mul, ← map_smul, e, map_sum]
  simp only [LinearMap.trace_smulRight, form_apply]

/-- EGNO 7.10.10(vii), the trace of an arbitrary linear endomorphism. -/
theorem trace_eq (hI : I ∈ leftIntegrals ε) (hL : L ∈ leftIntegrals (dualCounit k H))
    (norm : L.ofConv I = 1) (r : Coalgebra.Repr k I ι) (A : Module.End k H) :
    let S := LinearEquiv.ofBijective _ (finite_antipode_bijective k H)
    LinearMap.trace k H A = ∑ i ∈ r.index, L.ofConv (A (S.symm (r.left i)) * r.right i) := by
  let S := LinearEquiv.ofBijective _ (finite_antipode_bijective k H)
  have e : (A ∘ₗ S.symm.toLinearMap) ∘ₗ antipode k = A :=
    LinearMap.ext fun x => congrArg A (S.symm_apply_apply x)
  have h := trace_comp_antipode k H hI hL r (A ∘ₗ S.symm.toLinearMap)
  rw [norm, one_mul, e] at h
  exact h

/-- EGNO 7.10.10(viii), the trace of the square of the antipode. -/
theorem trace_antipode_sq (hI : I ∈ leftIntegrals ε)
    (hL : L ∈ leftIntegrals (dualCounit k H)) (norm : L.ofConv I = 1) :
    LinearMap.trace k H (antipode k ^ 2) = Coalgebra.counit (R := k) I * L.ofConv 1 := by
  have h := trace_comp_antipode k H hI hL (ℛ k I) (antipode k)
  rw [norm, one_mul, ← map_sum, sum_antipode_mul_eq_smul, map_smul, smul_eq_mul] at h
  rw [pow_two]
  exact h

/-- EGNO 7.10.10(ix). Both algebras are semisimple precisely when the trace
is nonzero. This uses the same multiplication for the dual and its coopposite. -/
theorem semisimple_iff_trace_antipode_sq_ne_zero :
    IsSemisimpleRing H ∧ IsSemisimpleRing D ↔
      LinearMap.trace k H (antipode k ^ 2) ≠ 0 := by
  obtain ⟨t, ht, f, hf, norm⟩ := exists_normalized_pair k H
  have nt : t ≠ 0 := fun h => by simp [h] at norm
  have nf : f ≠ 0 := fun h => by simp [h] at norm
  let := QuantumDouble.dualCopHopfAlgebra k H
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
  have h := (QuasiBialgebra.ofBialgebra_isQuasiHopf k H).semisimple_iff_counit_ne_zero ht nt
  have d := (QuasiBialgebra.ofBialgebra_isQuasiHopf k D).semisimple_iff_counit_ne_zero hf nf
  rw [trace_antipode_sq k H ht hf norm, mul_ne_zero_iff]
  exact and_congr h d

/-- EGNO 7.18.10 and the converse in 8.20.17, over any field. -/
theorem larson_radford :
    IsSemisimpleRing H ∧ IsCosemisimpleCoalgebra k H ↔
      LinearMap.trace k H (antipode k ^ 2) ≠ 0 := by
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
  let : IsArtinianRing D := IsArtinianRing.of_finite k D
  rw [← semisimple_iff_trace_antipode_sq_ne_zero, cosemisimple_iff_jacobson_eq_bot,
    IsArtinianRing.isSemisimpleRing_iff_jacobson (R := D)]

end CatLib.IntegralPairing
