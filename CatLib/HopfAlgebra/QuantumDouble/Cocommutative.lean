/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:33:53 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Presented
public import CatLib.HopfAlgebra.AntipodeInvolutive

/-! # The cross relation of the double after applying the dual counit -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "S⁻" => HasBijectiveAntipode.inverse (finite_antipode_bijective k H)
attribute [local instance] dualCopHopfAlgebra
variable [IsCocomm k H]

omit [FiniteDimensional k H] in
private def flipRepr (x : H) : Coalgebra.Repr k x (H × H) where
  index := (ℛ k x).index
  left := (ℛ k x).right
  right := (ℛ k x).left
  eq := by
    have e := congrArg (TensorProduct.comm k H H) (ℛ k x).eq
    simpa only [map_sum,TensorProduct.comm_tmul,comm_comul] using e

private theorem inverse_eq (x : H) : (S⁻) x = antipode k x := by
  have e : antipode k (antipode k x) = x :=
    LinearMap.congr_fun (antipode_sq_of_cocomm k H) x
  exact (finite_antipode_bijective k H).1 (by rw [HasBijectiveAntipode.antipode_inverse,e])

private theorem contraction (φ : D) (x : H) :
    ∑ i ∈ (ℛ k x).index, φ.ofConv ((ℛ k x).right i * (S⁻) ((ℛ k x).left i)) =
      counit (R:=k) x * φ.ofConv 1 := by
  simp only [inverse_eq,← map_sum]
  rw [show ∑ i ∈ (ℛ k x).index, (ℛ k x).right i * antipode k ((ℛ k x).left i) =
      counit (R:=k) x • (1:H) from sum_mul_antipode_eq_smul (flipRepr k H x),map_smul]
  rfl

private def contractOuter (φ : D) : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
  let m := LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
      (S⁻).toLinearMap.rTensor H
  (TensorProduct.rid k H).toLinearMap ∘ₗ (φ.ofConv ∘ₗ m).lTensor H

omit [IsCocomm k H] in
private theorem contractOuter_apply (φ : D) (x y z : H) :
    contractOuter k H φ (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = φ.ofConv (z * (S⁻) y) • x := by
  simp [contractOuter]

def dualScalar : D →ₐ[k] H :=
  (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k (D))

/-- Cocommutativity interchanges the first two legs. The remaining two
cancel under multiplication after applying the inverse antipode. -/
theorem cross_counit (φ : D) (a : H) :
    dualScalar k H φ * AlgHom.id k H a =
      OrderedPresentation.ordered (AlgHom.id k H) (dualScalar k H) (cross k H φ a) := by
  have e := congrArg (contractOuter k H φ)
    (sum_tmul_tmul_eq (ℛ k a) (fun i => flipRepr k H ((ℛ k a).left i))
      (fun i => ℛ k ((ℛ k a).right i)))
  simp only [map_sum,contractOuter_apply,flipRepr] at e
  have p (x : H) (ψ : D) : x * dualScalar k H ψ = ψ.ofConv 1 • x := by
    change x * algebraMap k H (ψ.ofConv 1) = _
    rw [Algebra.smul_def,Algebra.commutes]
  simp only [cross,map_sum,OrderedPresentation.ordered_tmul,AlgHom.id_apply,p,
    translateDual_apply,mul_one]
  rw [e]
  change algebraMap k H (φ.ofConv 1) * a = _
  simp only [← Finset.sum_smul,contraction]
  rw [← Algebra.smul_def]
  have h : ∑ i ∈ (ℛ k a).index, counit (R:=k) ((ℛ k a).right i) • (ℛ k a).left i = a :=
    sum_counit_smul (flipRepr k H a)
  conv => lhs; rhs; rw [← h]
  simp only [Finset.smul_sum,mul_smul]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end CatLib.QuantumDouble
