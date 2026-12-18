/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:54:43 +08:00
-/
module

public import CatLib.HopfAlgebra.RegularCharacter
public import CatLib.HopfAlgebra.LarsonRadfordInvolutive
public import CatLib.HopfAlgebra.QuantumDouble.IntegralRotation

/-! # Regular characters and the normalized integral of a semisimple Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Coalgebra WithConv QuantumDouble IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

section Trace
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- For an involutive Hopf algebra the regular character is proportional
to any nonzero left integral of the dual. -/
theorem regular_trace (inv : (antipode k (A := H))^2 = 1)
    {L : WithConv (Module.Dual k H)} (hL : L ∈ leftIntegrals (dualCounit k H))
    (nL : L ≠ 0) (a : H) :
    L.ofConv 1 * (regularCharacter k H).ofConv a = (finrank k H : k) * L.ofConv a := by
  obtain ⟨I,hI,ne⟩ := exists_leftIntegral k H
  have nz := apply_leftIntegral_ne_zero k H hL nL hI ne
  have e (x : H) : L.ofConv I * (regularCharacter k H).ofConv x =
      counit (R := k) I * L.ofConv x := by
    have h := trace_comp_antipode k H hI hL (ℛ k I) (LinearMap.mulLeft k x ∘ₗ antipode k)
    change L.ofConv I * LinearMap.trace k H
      (LinearMap.mulLeft k x * ((antipode k (A := H)) ^ 2)) =
      ∑ i ∈ (ℛ k I).index, L.ofConv (x * antipode k ((ℛ k I).left i) * (ℛ k I).right i) at h
    simp only [inv,mul_one,mul_assoc, ← map_sum,← Finset.mul_sum,sum_antipode_mul_eq_smul,
      mul_smul_comm,map_smul,smul_eq_mul] at h
    exact h
  have d := e 1
  rw [regularCharacter_apply,LinearMap.mulLeft_one,LinearMap.trace_id] at d
  apply mul_left_cancel₀ nz
  rw [mul_left_comm, e, ← mul_assoc (L.ofConv I), d]
  ring

end Trace

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [CharZero k] [IsSemisimpleRing H]
local notation "D" => WithConv (Module.Dual k H)
local notation "N" => finrank k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "S" => antipode k (A := H)
set_option maxHeartbeats 700000

attribute [local instance] dualHopfAlgebra dualFinite

omit [IsSemisimpleRing H] in
theorem dim_ne_zero : ((N) : k) ≠ 0 := by
  have h : Nontrivial H := ⟨0,1,fun e => zero_ne_one (α := k)
    (by simpa using congrArg (ε) e)⟩
  exact Nat.cast_ne_zero.mpr finrank_pos.ne'

def integral : H := (exists_normalized_leftIntegral_of_isSemisimpleRing (ε)).choose

local notation "I₀" => integral k H

section
omit [FiniteDimensional k H] [CharZero k]

theorem integral_mem : (I₀) ∈ leftIntegrals (ε) :=
  (exists_normalized_leftIntegral_of_isSemisimpleRing (ε)).choose_spec.1

theorem integral_norm : (ε) (I₀) = 1 :=
  (exists_normalized_leftIntegral_of_isSemisimpleRing (ε)).choose_spec.2

end

omit [FiniteDimensional k H] [CharZero k] in
theorem integral_mul (a : H) : (I₀) * a = (ε) a • (I₀) :=
  (show (I₀) ∈ rightIntegrals (ε) from
    (hasCoincidentIntegrals_of_isSemisimpleRing (ε)).le (integral_mem k H)) a

omit [FiniteDimensional k H] [CharZero k] in
theorem integral_mul_self : (I₀) * (I₀) = (I₀) := by
  rw [integral_mul,integral_norm,one_smul]

omit [CharZero k] in
theorem regular_integral : (regularCharacter k H).ofConv (I₀) = 1 := by
  have eq : LinearMap.mulLeft k (I₀) = (ε).toLinearMap.smulRight (I₀) :=
    LinearMap.ext (integral_mul k H)
  rw [regularCharacter_apply,eq,LinearMap.trace_smulRight]
  exact integral_norm k H

theorem dual_trace (f : D) :
    LinearMap.trace k (D) (LinearMap.mulLeft k f) = ((N) : k) * f.ofConv (I₀) := by
  have inv : antipode k (A := D) ^ 2 = 1 := by
    apply LinearMap.ext
    intro a
    apply WithConv.ext
    ext x
    exact congrArg a.ofConv (DFunLike.congr_fun (antipode_sq_eq_one k H) x)
  have nz : bidual k H (I₀) ≠ 0 := by
    intro e
    have z := (bidual k H).injective (e.trans (map_zero _).symm)
    exact zero_ne_one (α := k) (by simpa [z] using integral_norm k H)
  have h := regular_trace k (D) inv (bidual_leftIntegral k H (integral_mem k H)) nz f
  have norm : (bidual k H (I₀)).ofConv 1 = 1 := integral_norm k H
  rw [norm,one_mul, (WithConv.linearEquiv k (Module.Dual k H)).finrank_eq,
    Subspace.dual_finrank_eq,bidual_apply] at h
  exact h

theorem cyclic (f g : D) : (f*g).ofConv (I₀) = (g*f).ofConv (I₀) := by
  apply mul_left_cancel₀ (dim_ne_zero k H)
  rw [← dual_trace,← dual_trace, LinearMap.mulLeft_mul,LinearMap.mulLeft_mul,
    LinearMap.trace_comp_comm']

end CatLib.HigherIndicator
