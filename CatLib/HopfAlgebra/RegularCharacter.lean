/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:53:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import Mathlib.LinearAlgebra.Trace

/-! # The regular character of a finite-dimensional Hopf algebra

Passman–Quinn, *Involutory Hopf algebras*, Lemma 1. The diagonal left
action on H ⊗ H is isomorphic to left multiplication on its first factor.
Taking traces proves that the regular character squares under convolution
to the dimension times itself, in arbitrary characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing
open Module Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
local notation "T" => H ⊗[k] H

/-- The map taking x ⊗ y to Δ(x)(1 ⊗ y). -/
def diagonalAction : Module.End k (T) :=
  TensorProduct.lift ((LinearMap.mul k (T)).compl₁₂ comul (TensorProduct.mk k H H 1))

theorem diagonalAction_tmul (x y : H) :
    diagonalAction k H (x ⊗ₜ[k] y) = comul (R := k) x * (1 ⊗ₜ[k] y) := rfl

theorem diagonalAction_surjective : Function.Surjective (diagonalAction k H) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add ..⟩
  | tmul x y =>
    let r := ℛ k x
    let s := fun i => ℛ k (r.left i)
    let t := fun i => ℛ k (r.right i)
    let m := LinearMap.mulRight k y ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).lTensor H
    have e := congrArg (m.lTensor H) (sum_tmul_tmul_eq r s t)
    simp only [m, LinearMap.comp_apply, map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      LinearMap.mulRight_apply] at e
    refine ⟨∑ i ∈ r.index, r.left i ⊗ₜ[k] (antipode k (r.right i) * y), ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ (e.trans ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [diagonalAction_tmul, ← (s i).eq, Finset.sum_mul]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc]
    · simp only [← TensorProduct.tmul_sum, ← Finset.sum_mul, sum_mul_antipode_eq_smul,
        smul_mul_assoc, one_mul]
      have h := congrArg (LinearMap.toSpanSingleton k H y |>.lTensor H) (sum_tmul_counit_eq r)
      simpa only [map_sum, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul] using h

variable [FiniteDimensional k H]

/-- The regular character as an element of the ordinary Hopf dual. -/
def regularCharacter : WithConv (Dual k H) :=
  toConv (LinearMap.trace k H ∘ₗ LinearMap.mul k H)

omit [FiniteDimensional k H] in
theorem regularCharacter_apply (x : H) :
    (regularCharacter k H).ofConv x = LinearMap.trace k H (LinearMap.mulLeft k x) := rfl

/-- The trace of the diagonal action is dim H times the regular character. -/
theorem trace_mulLeft_comul (x : H) :
    LinearMap.trace k (T) (LinearMap.mulLeft k (comul (R := k) x)) =
      (finrank k H : k) * (regularCharacter k H).ofConv x := by
  let e := LinearEquiv.ofBijective (diagonalAction k H)
    ⟨LinearMap.injective_iff_surjective.mpr (diagonalAction_surjective k H), diagonalAction_surjective k H⟩
  have eq : LinearMap.mulLeft k (comul (R := k) x) =
      e.conj (TensorProduct.map (LinearMap.mulLeft k x) LinearMap.id) := by
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    change LinearMap.mulLeft k _ (diagonalAction k H z) = diagonalAction k H _
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [diagonalAction_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.mulLeft_apply, Bialgebra.comul_mul, mul_assoc]
  rw [eq, LinearMap.trace_conj', LinearMap.trace_tensorProduct', LinearMap.trace_id,
    regularCharacter_apply, mul_comm]

/-- The convolution square of the regular character. -/
theorem regularCharacter_sq :
    regularCharacter k H ^ 2 = (finrank k H : k) • regularCharacter k H := by
  apply ofConv_injective
  apply LinearMap.ext
  intro x
  rw [pow_two, (ℛ k x).convMul_apply, ofConv_smul, LinearMap.smul_apply, smul_eq_mul,
    ← trace_mulLeft_comul, ← (ℛ k x).eq]
  change _ = LinearMap.trace k (T) ((LinearMap.mul k (T)) _)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (x y : H) : (LinearMap.mul k (T)) (x ⊗ₜ[k] y) =
      TensorProduct.map (LinearMap.mulLeft k x) (LinearMap.mulLeft k y) := by
    ext a b
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [h, LinearMap.trace_tensorProduct']
  rfl

/-- The regular character is unchanged by the squared antipode. -/
theorem regularCharacter_antipode_sq (x : H) :
    (regularCharacter k H).ofConv (antipode k (antipode k x)) = (regularCharacter k H).ofConv x := by
  let e := LinearEquiv.ofBijective _ (finite_antipode_bijective k H)
  let a := e.trans e
  have eq : LinearMap.mulLeft k (antipode k (antipode k x)) = a.conj (LinearMap.mulLeft k x) := by
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := a.surjective z
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, a.symm_apply_apply]
    change antipode k (antipode k x) * antipode k (antipode k z) =
      antipode k (antipode k (x * z))
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib]
  rw [regularCharacter_apply, eq, LinearMap.trace_conj', regularCharacter_apply]

end CatLib.IntegralPairing
