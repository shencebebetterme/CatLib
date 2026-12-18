/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:30:56 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.InductionProperty
public import CatLib.HopfAlgebra.Lifting.Separability
public import CatLib.HopfAlgebra.QuantumDouble.Semisimple

/-! # The character of an induced module on every double element -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Coalgebra WithConv QuantumDouble IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

section
variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    {t : A} {ι : Type*} (r : Coalgebra.Repr k t ι)

/-- The adjoint action of an integral. -/
def adjointAverage (x : A) :=
  ∑ i ∈ r.index, r.left i * (x * antipode k (r.right i))

theorem average_central (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k A)) (x a : A) :
    a * adjointAverage r x = adjointAverage r x * a := by
  have h := HopfLifting.move_multiplier ht r (AlgHom.id k A) (LinearMap.mulLeft k x) a
  simpa only [AlgHom.id_apply,LinearMap.mulLeft_apply,adjointAverage,Finset.sum_mul,mul_assoc]
    using h

omit [FiniteDimensional k A] in
theorem average_fixed (norm : counit («R» := k) t = 1) (x : A) (hx : ∀ a, a*x = x*a) :
    adjointAverage r x = x := by
  simpa only [adjointAverage,AlgHom.id_apply,hx] using
    HopfLifting.normalized_contraction r (AlgHom.id k A) norm x

omit [FiniteDimensional k A] in
theorem average_trace (norm : counit («R» := k) t = 1) (inv : ∀ x : A, antipode k (antipode k x) = x)
    {Y : Type*} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (σ : A →ₐ[k] End k Y) (x : A) :
    LinearMap.trace k Y (σ (adjointAverage r x)) = LinearMap.trace k Y (σ x) := by
  have h := sum_antipode_mul_eq_algebraMap_counit r
  rw [norm,map_one] at h
  have e := congrArg (antipode k) h
  simp only [map_sum,antipode_mul_antidistrib,inv,antipode_one] at e
  have step (a b : A) : LinearMap.trace k Y (σ (a * (x*b))) =
      LinearMap.trace k Y (σ (x * (b*a))) := by
    rw [map_mul,LinearMap.trace_mul_comm,← map_mul,mul_assoc]
  simp only [adjointAverage,map_sum,step]
  rw [← map_sum,← map_sum,← Finset.mul_sum,e,mul_one]

end
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "N" => finrank k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "S" => antipode k (A := H)
local notation "I₀" => integral k H
set_option maxHeartbeats 700000

variable {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)
local notation "T" => Units.val (canonical k H)
local notation "L" => Algebra.lmul k (D)
local notation "P" => HopfIndicator.power k H
attribute [local instance] dualFinite

open HopfExponent HopfExponent.Det
local notation "B" => reconstructed k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (quasitriangular k H))
local notation "J" => ofAlgebra k H
local notation "s" => (antipode k (A := reconstructed k H)) ∘ₗ AlgHom.toLinearMap (ofDual k H)
local notation "E" => code k H
local notation "W" => V ⊗[k] D
local notation "R" => pair π (L)

variable [CharZero k] [IsSemisimpleRing H]

variable (H) in
theorem double_semisimple : IsSemisimpleRing (B) := by
  let : IsArtinianRing (D) := IsArtinianRing.of_finite k (D)
  let : IsSemisimpleRing (D) :=
    (IsArtinianRing.isSemisimpleRing_iff_jacobson («R» := D)).mpr
      (cosemisimple_of_semisimple_charZero k H).jacobson_eq_bot
  exact isSemisimpleRing_reconstructed k H

variable (H) in
def doubleIntegral : B :=
  letI := double_semisimple k H
  (exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k (B))).choose

variable (H) in
theorem double_normalized :
    doubleIntegral k H ∈ leftIntegrals (Bialgebra.counitAlgHom k (B)) ∧
    counit («R» := k) (doubleIntegral k H) = 1 := by
  let := double_semisimple k H
  exact (exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k (B))).choose_spec

variable [FiniteDimensional k V]

def pairing (y : B) : k := (character k π).ofConv (eval k H (I₀) ((E).symm y))

omit [CharZero k] [FiniteDimensional k V] in
theorem pairing_apply (p : D) (x : H) :
    pairing k π (ofDual k H p * (J) x) = p.ofConv (I₀) * (character k π).ofConv x := by
  have hl := antipode_mem_left k H
    ((hasCoincidentIntegrals_of_isSemisimpleRing (ε)).le (integral_mem k H))
  have e := hl (I₀)
  have norm : (ε) ((S) (I₀)) = 1 := (counit_antipode _).trans (integral_norm k H)
  rw [integral_norm,one_smul,integral_mul,norm,one_smul] at e
  let f := (dualCopAntipode k H).symm p
  have eq : (E) (x ⊗ₜ[k] f) = ofDual k H p * (J) x := by
    rw [code_tmul,antipode_ofDual,LinearEquiv.apply_symm_apply]
  have v : f.ofConv (I₀) = p.ofConv (I₀) :=
    congrArg p.ofConv e.symm
  rw [← eq,pairing,LinearEquiv.symm_apply_apply,eval_tmul,map_smul,smul_eq_mul,v]

/-- KSZ Proposition 6.4 with the normalized adjoint projection. -/
theorem induced_character (x : B) :
    LinearMap.trace k (W) (induced k π x) = ((N) : k) *
      pairing k π (adjointAverage (ℛ k (doubleIntegral k H)) x) := by
  let r := ℛ k (doubleIntegral k H)
  rw [← average_trace r (double_normalized k H).2 (double_involutive k H (antipode_sq_eq_one k H))
    (induced k π) x,induced_central k π _ (average_central r (double_normalized k H).1 x),
    trace_pair]
  rfl

end CatLib.HigherIndicator
