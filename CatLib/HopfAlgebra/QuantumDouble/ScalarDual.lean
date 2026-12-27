/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:33:03 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Presented
public import CatLib.HopfAlgebra.Exponent.Specialization

/-! # Extending the coopposite dual and the translated functionals -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble.Scalar
open Coalgebra WithConv HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

universe u
variable (k K H : Type u) [Field k] [Field K] [Algebra k K] [Ring H] [HopfAlgebra k H]
local notation "A" => K ⊗[k] H
local notation "D" => WithConv (Module.Dual k H)
local notation "T" => WithConv (Module.Dual K (K ⊗[k] H))
attribute [local instance] dualCopHopfAlgebra

def extend (φ : D) : T :=
  toConv (((Algebra.linearMap k K).comp φ.ofConv).liftBaseChange K)

theorem extend_eval (φ : D) (a : K) (x : H) :
    (extend k K H φ).ofConv (a ⊗ₜ[k] x) = a * algebraMap k K (φ.ofConv x) := rfl

theorem ext_dual {φ ψ : T} (h : ∀ x : H, φ.ofConv (1 ⊗ₜ[k] x) = ψ.ofConv (1 ⊗ₜ[k] x)) :
    φ = ψ := by
  apply WithConv.ext
  ext x
  exact h x

theorem extend_mul (φ ψ : D) :
    extend k K H (φ*ψ) = extend k K H φ * extend k K H ψ := by
  apply ext_dual k K H
  intro x
  rw [extend_eval,one_mul,LinearMap.convMul_apply,LinearMap.convMul_apply,
    ← HopfExponent.extend_repr k H K (ℛ k x),← (ℛ k x).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,extend_eval,one_mul,map_mul]

def dual : D →ₐ[k] T where
  toFun := extend k K H
  map_zero' := by
    apply ext_dual k K H
    intro x
    rw [extend_eval]
    simp
  map_add' φ ψ := by
    apply ext_dual k K H
    intro x
    simp only [ofConv_add, LinearMap.add_apply, extend_eval, map_add, mul_add]
  map_one' := by
    apply ext_dual k K H
    intro x
    rw [extend_eval,one_mul,LinearMap.convOne_apply,LinearMap.convOne_apply]
    exact Algebra.algebraMap_eq_smul_one _
  map_mul' := extend_mul k K H
  commutes' a := by
    apply ext_dual k K H
    intro x
    rw [extend_eval,one_mul,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    simp [Algebra.smul_def, -Hopf.Dual.ofConv_apply]

variable [FiniteDimensional k H]

theorem inverse_extend (a : H) :
    HasBijectiveAntipode.inverse (finite_antipode_bijective K (A)) (1 ⊗ₜ[k] a) =
      1 ⊗ₜ[k] HasBijectiveAntipode.inverse (finite_antipode_bijective k H) a := by
  apply (finite_antipode_bijective K (A)).1
  rw [HasBijectiveAntipode.antipode_inverse]
  simp [TensorProduct.antipode_def,HasBijectiveAntipode.antipode_inverse]

theorem translate_extend (φ : D) (x y : H) :
    extend k K H (translateDual k H φ x y) =
      translateDual K (A) (extend k K H φ) (1 ⊗ₜ[k] x) (1 ⊗ₜ[k] y) := by
  apply ext_dual k K H
  intro a
  rw [extend_eval,translateDual_apply,translateDual_apply,inverse_extend,
    Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul,
    extend_eval,one_mul,one_mul]

theorem dual_comul_extend {ι : Type*} (φ : D) (r : Coalgebra.Repr k φ ι) :
    ∑ i ∈ r.index, extend k K H (r.left i) ⊗ₜ[K] extend k K H (r.right i) =
      comul (R := K) (extend k K H φ) := by
  apply (dualPair K (A)).injective
  apply TensorProduct.ext'
  intro a b
  rw [dualCop_comul,dualCopComul_apply]
  induction a with
  | add x y hx hy => rw [TensorProduct.add_tmul,map_add,hx,hy,mul_add,map_add]
  | tmul c x =>
    induction b with
    | add y z hy hz => rw [TensorProduct.tmul_add,map_add,hy,hz,add_mul,map_add]
    | tmul d y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,extend_eval,← dual_repr_apply k H φ r,
        map_sum,map_sum,Finset.mul_sum]
      simp only [LinearMap.sum_apply,dualPair_tmul,extend_eval,map_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

omit [FiniteDimensional k H] in
theorem extend_basis {ι : Type*} (b : Module.Basis ι k H) (i : ι) :
    extend k K H (toConv (b.coord i)) = toConv ((b.baseChange K).coord i) := by
  apply ext_dual k K H
  intro x
  rw [extend_eval]
  simp [Module.Basis.coord_apply,Module.Basis.baseChange_repr_tmul,
    Algebra.algebraMap_eq_smul_one]

end CatLib.QuantumDouble.Scalar
