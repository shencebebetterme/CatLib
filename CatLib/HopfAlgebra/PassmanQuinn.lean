/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:58:01 +08:00
-/
module

public import CatLib.HopfAlgebra.TraceElement
public import CatLib.HopfAlgebra.InvolutionTraceBound

/-! # Antipode involutivity in large positive characteristic

Passman–Quinn, *Involutory Hopf algebras*, Theorem 7.
The regular trace element divided by the dimension is an idempotent.
Its image is stable under S², and the integer trace bound applies.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing
open Module LinearMap HopfAlgebra WithConv
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsSemisimpleRing H]
local notation "S" => antipode k (A := H)
local notation "T" => LinearMap.mulLeft k (traceElement k H)

/-- EGNO 9.16.2 for characteristic greater than the squared dimension.
There is no lift or algebraic closedness assumption. -/
theorem antipode_sq_of_large_char {p : ℕ} [CharP k p] (co : IsCosemisimpleCoalgebra k H)
    (large : finrank k H ^ 2 < p) : (S) ^ 2 = 1 := by
  have nz := (larson_radford k H).mp ⟨inferInstance, co⟩
  let := ((semisimple_iff_trace_antipode_sq_ne_zero k H).mpr nz).2
  let d := (finrank k H : k)
  have hn : d ≠ 0 := finrank_ne_zero_of_semisimple_pair k H co
  let E := d⁻¹ • (T)
  have idem : IsIdempotentElem E := by
    change E * E = E
    unfold E
    rw [smul_mul_assoc,mul_smul_comm,← pow_two,mulLeft_traceElement_sq]
    exact congrArg (d⁻¹ • ·) (inv_smul_smul₀ hn (T))
  have tr : trace k H ((S) ^ 2) = d * trace k H (E * (S) ^ 2) := by
    rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc]
    unfold E
    rw [smul_inv_smul₀ hn, trace_mulLeft_traceElement]
  have fourth : ((S) ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]
    exact antipode_four_of_semisimple_dual k H
  have ne : (1 : H) ≠ 0 := fun h => one_ne_zero (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k H) h)
  have fixed : ((S) ^ 2) 1 = 1 := by simp [pow_two]
  exact involutive_trace_bound large fourth idem
    ((commute_traceElement_antipode_sq k H).smul_left _) nz tr fixed ne

end CatLib.IntegralPairing
