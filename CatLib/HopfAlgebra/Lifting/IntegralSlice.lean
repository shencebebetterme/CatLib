/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:01:56 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairingNakayama
public import CatLib.HopfAlgebra.QuantumDouble.SemisimpleIntegrals

/-! # Contracting the last tensor factor of a diagonal centralizer

For a unimodular finite-dimensional Hopf algebra H and a left integral λ
of its dual, the Nakayama identity makes λ invariant under the adjoint
action. Consequently id ⊗ λ takes the centralizer of (ρ ⊗ id)Δ into
the centralizer of ρ. This is the centralizer property needed for the
contracting homotopy in Etingof–Gelaki, §1.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open HopfAlgebra Module WithConv Coalgebra IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k H B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]
local notation "T" => B ⊗[k] H

/-- Apply a functional to the last tensor factor. -/
def slice (φ : Dual k H) : T →ₗ[k] B :=
  (TensorProduct.rid k B).toLinearMap ∘ₗ φ.lTensor B

@[simp] theorem slice_tmul (φ : Dual k H) (b : B) (x : H) :
    slice φ (b ⊗ₜ[k] x) = φ x • b := rfl

theorem slice_left (φ : Dual k H) (b : B) (z : T) :
    slice φ ((b ⊗ₜ[k] 1) * z) = b * slice φ z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [mul_add, hx, hy]
  | tmul a x => simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem slice_right (φ : Dual k H) (b : B) (z : T) :
    slice φ (z * (b ⊗ₜ[k] 1)) = slice φ z * b := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [add_mul, hx, hy]
  | tmul a x => simp [Algebra.TensorProduct.tmul_mul_tmul]

variable [FiniteDimensional k H] [IsSemisimpleRing H] {L : WithConv (Dual k H)}
    (hL : L ∈ leftIntegrals (dualCounit k H))

include hL in
/-- Invariance of a dual integral under the adjoint action. -/
theorem adjoint_integral (a x : H) {ι : Type*} (r : Coalgebra.Repr k x ι) :
    ∑ i ∈ r.index, L.ofConv (r.left i * a * antipode k (r.right i)) =
      counit (R := k) x * L.ofConv a := by
  have term (u v : H) : L.ofConv (u * a * antipode k v) =
      L.ofConv (a * antipode k (antipode k u * v)) := by
    rw [mul_assoc, ← nakayama_of_coincident k H
      (hasCoincidentIntegrals_of_isSemisimpleRing _) hL, mul_assoc, antipode_mul_antidistrib]
  simp_rw [term]
  rw [← map_sum, ← Finset.mul_sum, ← map_sum, sum_antipode_mul_eq_smul,
    map_smul, antipode_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul]

include hL in
theorem adjoint_slice (z : T) (x : H) {ι : Type*} (r : Coalgebra.Repr k x ι) :
    slice L.ofConv (∑ i ∈ r.index,
      ((1 : B) ⊗ₜ[k] r.left i) * z * (1 ⊗ₜ[k] antipode k (r.right i))) =
      counit (R := k) x • slice L.ofConv z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [mul_add,add_mul,Finset.sum_add_distrib,map_add,smul_add,hz,hw]
  | tmul a y =>
    simp only [map_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, slice_tmul]
    rw [← Finset.sum_smul, adjoint_integral hL _ x r, mul_smul]

/-- Diagonal action of H on the left through ρ and the right by itself. -/
def diagonal (ρ : H →ₐ[k] B) : H →ₐ[k] T :=
  (Algebra.TensorProduct.map ρ (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H)

include hL in
/-- The dual integral preserves diagonal centralizers, for an arbitrary
algebra target of the first leg. -/
theorem slice_commute (ρ : H →ₐ[k] B) (z : T)
    (central : ∀ x, Commute z (diagonal ρ x)) (x : H) :
    Commute (slice L.ofConv z) (ρ x) := by
  let i : H →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp ρ
  let j : H →ₐ[k] T := Algebra.TensorProduct.includeRight
  let f := toConv i.toLinearMap
  let g := toConv j.toLinearMap
  let s := toConv (j.toLinearMap ∘ₗ antipode k)
  let gz := toConv (LinearMap.mulRight k z ∘ₗ j.toLinearMap)
  have cancel : g * s = 1 := by
    apply WithConv.ext
    have eq := LinearMap.algHom_comp_convMul_distrib j
      (toConv LinearMap.id) (toConv (antipode k (A := H)))
    rw [LinearMap.id_mul_antipode, LinearMap.algHom_comp_convOne] at eq
    exact eq.symm
  have prod (a : H) : (f * g).ofConv a = diagonal ρ a := by
    let r := ℛ k a
    rw [r.convMul_apply]
    change (∑ t ∈ r.index, (ρ (r.left t) ⊗ₜ[k] (1 : H)) * (1 ⊗ₜ[k] r.right t)) =
      TensorProduct.map ρ.toLinearMap LinearMap.id (comul (R := k) a)
    rw [← r.eq, map_sum]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have swap (a : H) : (f * gz).ofConv a = z * (f * g).ofConv a := by
    rw [prod, (central a).eq, ← prod, (ℛ k a).convMul_apply, (ℛ k a).convMul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  have eq : (f * (gz * s)).ofConv x = z * f.ofConv x := by
    have e : (f * gz * s).ofConv x = z * (f * g * s).ofConv x := by
      rw [(ℛ k x).convMul_apply, (ℛ k x).convMul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [swap, mul_assoc]
    rwa [mul_assoc, mul_assoc f g, cancel, mul_one] at e
  have sliceEq (a : H) :
      slice L.ofConv ((gz * s).ofConv a) = counit (R := k) a • slice L.ofConv z := by
    rw [(ℛ k a).convMul_apply]
    exact adjoint_slice hL z a (ℛ k a)
  let r := ℛ k x
  have hr := congrArg (fun w => slice L.ofConv w) eq
  rw [r.convMul_apply, map_sum] at hr
  change (∑ t ∈ r.index, slice L.ofConv
    ((ρ (r.left t) ⊗ₜ[k] 1) * (gz * s).ofConv (r.right t))) =
    slice L.ofConv (z * (ρ x ⊗ₜ[k] 1)) at hr
  simp only [slice_left, slice_right, sliceEq, mul_smul_comm, ← smul_mul_assoc,
    ← Finset.sum_mul] at hr
  simp only [← map_smul, ← map_sum] at hr
  have red := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq r)
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at red
  rw [red] at hr
  exact hr.symm

end CatLib.HopfLifting
