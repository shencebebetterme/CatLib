/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:37:25 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.ScalarExtension
public import CatLib.HopfAlgebra.Quantum.ExtendScalars
public import CatLib.HopfAlgebra.Exponent.Center

/-! # Scalar extension preserves the canonical R-matrix and all monodromy tests -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble.Scalar
open HopfExponent QuasitriangularStructure Coalgebra WithConv HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

universe u
variable (k K H : Type u) [Field k] [Field K] [Algebra k K] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H]
local notation "A" => K ⊗[k] H
local notation "D" => WithConv (Module.Dual k H)
local notation "T" => WithConv (Module.Dual K (K ⊗[k] H))
attribute [local instance] dualCopHopfAlgebra
local notation "P" => Presented k H
local notation "Q" => reconstructed K (A)
local notation "B" => reconstructed k H

theorem liftTwo_injective : Function.Injective (liftTwo (k := k) (H := H) K) := by
  let b := Module.finBasis k H
  let c := b.baseChange K
  let e := ((b.tensorProduct b).baseChange K).equiv (c.tensorProduct c) (Equiv.refl _)
  have eq : (liftTwo (k := k) (H := H) K).toLinearMap =
      (e.toLinearMap.restrictScalars k).comp (TensorProduct.mk k K (H ⊗[k] H) 1) := by
    apply (b.tensorProduct b).ext
    rintro ⟨i,j⟩
    change liftTwo K _ = e (1 ⊗ₜ[k] _)
    unfold e
    rw [← Module.Basis.baseChange_apply,Module.Basis.equiv_apply,Equiv.refl_apply,
      Module.Basis.tensorProduct_apply,Module.Basis.tensorProduct_apply,liftTwo_tmul]
    simp only [c,Module.Basis.baseChange_apply]
  change Function.Injective (liftTwo (k := k) (H := H) K).toLinearMap
  rw [eq]
  exact e.injective.comp (Module.Flat.tensorProduct_mk_injective k _ K)

def first : B ⊗[k] B ≃ₐ[k] P ⊗[k] P :=
  Algebra.TensorProduct.congr (presentationEquiv k H).symm (presentationEquiv k H).symm

def second : (K ⊗[k] P) ⊗[K] (K ⊗[k] P) ≃ₐ[K] Q ⊗[K] Q :=
  let e := AlgEquiv.ofBijective (lift k K H) (lift_bijective k K H)
  Algebra.TensorProduct.congr e e

theorem map_R :
    second k K H (liftTwo K (first k H (universalR k H).val)) = (universalR K (A)).val := by
  let b := Module.finBasis k H
  rw [universalR_eq_sum k H b,universalR_eq_sum K (A) (b.baseChange K),map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change lift k K H (1 ⊗ₜ[k] left k H (b i)) ⊗ₜ[K]
    lift k K H (1 ⊗ₜ[k] right k H (toConv (b.coord i))) = _
  rw [lift_left,lift_right,extend_basis,Module.Basis.baseChange_apply]
  rfl

theorem map_flip (x : B ⊗[k] B) :
    second k K H (liftTwo K (first k H (Algebra.TensorProduct.comm k (B) (B) x))) =
      Algebra.TensorProduct.comm K (Q) (Q) (second k K H (liftTwo K (first k H x))) := by
  induction x with
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add,ha,hb]

theorem map_monodromy :
    second k K H (liftTwo K (first k H (monodromy k H))) = monodromy K (A) := by
  change second k K H (liftTwo K (first k H
    (Algebra.TensorProduct.comm k (B) (B) (universalR k H).val * (universalR k H).val))) = _
  rw [map_mul,map_mul,map_mul,map_flip,map_R]
  rfl

/-- Scalar extension preserves and reflects each bound, even in positive characteristic. -/
theorem monodromy_iff (n m : ℕ) :
    (monodromy k H ^ n - 1)^m = 0 ↔ (monodromy K (A) ^ n - 1)^m = 0 := by
  rw [← (first k H).injective.eq_iff, ← (liftTwo_injective k K (P)).eq_iff,
    ← (second k K H).injective.eq_iff]
  simp only [map_pow,map_sub,map_one,map_zero,map_monodromy]

theorem double_iff (n m : ℕ) :
    (monodromy k (P) ^ n - 1)^m = 0 ↔ (monodromy K (Presented K (A)) ^ n - 1)^m = 0 := by
  obtain ⟨e,_,mF,_⟩ := FiniteModuleRep.restrict_fiberEquivalent K (equiv k K H)
  exact (monodromy_iff k K (P) n m).trans (tensor_invariant K e.functor n m).symm

end CatLib.QuantumDouble.Scalar
