/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:43:10 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SimplePowers
public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo
public import CatLib.HopfAlgebra.QuantumPlane.Binomial
public import CatLib.HopfAlgebra.Primitive.Ideal
public import CatLib.HopfAlgebra.FiniteBialgebraPrimitives

/-! # The Hopf quotient imposing only the simple-root powers -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Coalgebra Bialgebra HopfAlgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type*} [Field k] (D : Datum k ι) {l : ℕ} [NeZero l]
    (hw : ∀ i, IsPrimitiveRoot (D.w i i) l)
theorem skew_E_pow (i : ι) (root : IsPrimitiveRoot (D.w i i) l) :
    IsSkewPrimitiveElem k 1 (K D i ^ l) (E D i ^ l) := by
  constructor
  · rw [counit_pow,(isSkewPrimitive_E D i).counit_eq_zero,zero_pow (NeZero.ne l)]
  rw [comul_pow,(isSkewPrimitive_E D i).comul_eq_tmul_add_tmul,
    QuantumPlane.add_pow_root (a := 1 ⊗ₜ[k] E D i) (b := E D i ⊗ₜ[k] K D i) root]
  · simp [Algebra.TensorProduct.tmul_pow]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,K_mul_E,tmul_smul]

theorem skew_F_pow (i : ι) (root : IsPrimitiveRoot (D.w i i) l) :
    IsSkewPrimitiveElem k (Kinv D i ^ l) 1 (F D i ^ l) := by
  constructor
  · rw [counit_pow,(isSkewPrimitive_F D i).counit_eq_zero,zero_pow (NeZero.ne l)]
  rw [comul_pow,(isSkewPrimitive_F D i).comul_eq_tmul_add_tmul,add_comm,
    QuantumPlane.add_pow_root (a := F D i ⊗ₜ[k] 1) (b := Kinv D i ⊗ₜ[k] F D i) root]
  · simp [Algebra.TensorProduct.tmul_pow,add_comm]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,Kinv_mul_F,smul_tmul']

include hw

theorem simpleIdeal_hopf : Ideal.IsHopfIdeal k (simpleIdeal D l).asIdeal := by
  apply skew_span_hopf
  intro x hx
  change SimplePower D l x at hx
  have one : IsGroupLikeElem k (1 : U D) := (1 : GroupLike k (U D)).isGroupLikeElem_val
  have powK (i : ι) : IsGroupLikeElem k (K D i ^ l) := by
    exact ((⟨_,isGroupLike_K D i⟩ : GroupLike k (U D)) ^ l).isGroupLikeElem_val
  cases hx with
  | pos i => exact ⟨_,_,powK i,skew_E_pow D i (hw i)⟩
  | neg i => exact ⟨_,_,one,skew_F_pow D i (hw i)⟩
  | torus i =>
    refine ⟨K D i ^ l,1,one,?_,?_⟩
    · rw [map_sub,(powK i).counit_eq_one,one.counit_eq_one,sub_self]
    rw [map_sub,(powK i).comul_eq_tmul_self,one.comul_eq_tmul_self,tmul_sub,sub_tmul]
    abel

theorem finite_simple_powers {H : Type*} [Ring H] [Bialgebra k H]
    [CharZero k] [FiniteDimensional k H] (π : U D →ₐc[k] H)
    (torus : ∀ i, π (K D i)^l = 1) (i : ι) : π (E D i)^l = 0 ∧ π (F D i)^l = 0 := by
  have a := (skew_E_pow D i (hw i)).map π
  have c := (skew_F_pow D i (hw i)).map π
  have u : π (Kinv D i)^l = 1 := by
    have comm : Commute (Kinv D i) (K D i) := by simp [Commute,SemiconjBy]
    rw [← mul_one (π _ ^ l),← torus i,← map_pow,← map_pow,← map_mul,
      ← comm.mul_pow,Kinv_mul_K,one_pow,map_one,map_pow,torus]
  rw [map_one,map_pow,torus,map_pow] at a
  rw [map_one,map_pow,u,map_pow] at c
  exact ⟨finiteBialgebra_primitive_eq_zero a,finiteBialgebra_primitive_eq_zero c⟩

end CatLib.QuantumGroup
