/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:34:28 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.ScalarDual

/-! # The Drinfeld double commutes with extension of the ground field -/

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
  [FiniteDimensional k H]
local notation "A" => K ⊗[k] H
local notation "D" => WithConv (Module.Dual k H)
local notation "T" => WithConv (Module.Dual K (K ⊗[k] H))
attribute [local instance] dualCopHopfAlgebra
local notation "P" => Presented k H
local notation "Q" => reconstructed K (A)

local instance scalarAlgebra : Algebra k (Q) :=
  Algebra.compHom _ (algebraMap k K)

local instance scalarTower : IsScalarTower k K (Q) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def incl : H →ₐ[k] Q :=
  ((ofAlgebra K (A)).restrictScalars k).comp Algebra.TensorProduct.includeRight

local instance dualTower : IsScalarTower k K (T) := by
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  rw [ofConv_smul, ofConv_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  simp [Algebra.smul_def]

def functional : D →ₐ[k] Q :=
  ((ofDual K (A)).restrictScalars k).comp (dual k K H)

theorem cross_extend (φ : D) (a : H) :
    functional k K H φ * incl k K H a =
      OrderedPresentation.ordered (incl k K H) (functional k K H) (cross k H φ a) := by
  let r := ℛ k a
  change ofDual K (A) (extend k K H φ) * ofAlgebra K (A) (1 ⊗ₜ[k] a) = _
  rw [cross_relation_repr K (A) _ _ (HopfExponent.extendRepr k H K r)
    (fun i => HopfExponent.extendRepr k H K (ℛ k (r.left i)))]
  simp only [cross,HopfExponent.extendRepr,map_sum,ordered_tmul,OrderedPresentation.ordered_tmul,r]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun t => ofAlgebra K (A) _ * ofDual K (A) t)
    (translate_extend k K H φ _ _).symm

def form : P →ₐ[k] Q :=
  OrderedPresentation.lift (cross k H) _ _ (cross_extend k K H)

def lift : K ⊗[k] P →ₐ[K] Q :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) (form k K H) (fun _ _ => Algebra.commutes _ _)

theorem lift_one (x : P) : lift k K H (1 ⊗ₜ[k] x) = form k K H x := by
  rw [lift,Algebra.TensorProduct.lift_tmul,map_one,one_mul]

def left : H →ₐc[k] P :=
  (doubleEquiv k H).symm.toBialgHom.comp (ofBialgebra k H)

def right : D →ₐc[k] P :=
  (doubleEquiv k H).symm.toBialgHom.comp (ofDualBialgebra k H)

theorem left_eq (x : H) : left k H x = OrderedPresentation.left (cross k H) x := by
  apply (doubleEquiv k H).injective
  exact ((doubleEquiv k H).apply_symm_apply _).trans (presentationEquiv_left k H x).symm

theorem right_eq (φ : D) : right k H φ = OrderedPresentation.right (cross k H) φ := by
  apply (doubleEquiv k H).injective
  exact ((doubleEquiv k H).apply_symm_apply _).trans (presentationEquiv_right k H φ).symm

theorem lift_left (x : H) : lift k K H (1 ⊗ₜ[k] left k H x) =
    ofBialgebra K (A) (1 ⊗ₜ[k] x) := by
  rw [lift_one,left_eq]
  exact OrderedPresentation.lift_left (cross k H) _ _ (cross_extend k K H) x

theorem lift_right (φ : D) : lift k K H (1 ⊗ₜ[k] right k H φ) =
    ofDualBialgebra K (A) (extend k K H φ) := by
  rw [lift_one,right_eq]
  exact OrderedPresentation.lift_right (cross k H) _ _ (cross_extend k K H) φ

def sourceBasis {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :=
  ((b.tensorProduct (coordinateBasis k H b)).map (multiplicationEquiv k H)).baseChange K

theorem sourceBasis_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (i j : ι) :
    sourceBasis k K H b (i,j) =
      (1 ⊗ₜ[k] left k H (b i)) * (1 ⊗ₜ[k] right k H (toConv (b.coord j)) : K ⊗[k] P) := by
  rw [sourceBasis,Module.Basis.baseChange_apply,Module.Basis.map_apply,
    Module.Basis.tensorProduct_apply,coordinateBasis_apply,multiplicationEquiv_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,left_eq,right_eq]

theorem lift_bijective : Function.Bijective (lift k K H) := by
  let b := Module.finBasis k H
  let c := b.baseChange K
  let d := (c.tensorProduct (coordinateBasis K (A) c)).map (orderedEquiv K (A))
  let e := (sourceBasis k K H b).equiv d (Equiv.refl _)
  have eq : (lift k K H).toLinearMap = e.toLinearMap := by
    apply (sourceBasis k K H b).ext
    rintro ⟨i,j⟩
    change lift k K H _ = (sourceBasis k K H b).equiv d (Equiv.refl _) _
    rw [Module.Basis.equiv_apply,sourceBasis_apply,map_mul,lift_left,lift_right,extend_basis]
    simp only [d,c,Equiv.refl_apply,Module.Basis.map_apply,Module.Basis.tensorProduct_apply,
      coordinateBasis_apply,orderedEquiv_tmul,Module.Basis.baseChange_apply]
    rfl
  change Function.Bijective (lift k K H).toLinearMap
  rw [eq]
  exact e.bijective

theorem map_repr {B C : Type*} [Ring B] [Ring C] [Bialgebra k B] [Bialgebra k C]
    (f : B →ₐc[k] C) (x : B) {ι : Type*} (r : Coalgebra.Repr k x ι) :
    ∑ i ∈ r.index, f (r.left i) ⊗ₜ[k] f (r.right i) = comul (R := k) (f x) := by
  rw [← CoalgHomClass.map_comp_comul_apply f,← r.eq]
  simp only [map_sum,TensorProduct.map_tmul]
  rfl

theorem lift_comul_left (x : H) :
    Algebra.TensorProduct.map (lift k K H) (lift k K H)
      (comul (R := K) (1 ⊗ₜ[k] left k H x)) =
    comul (R := K) (lift k K H (1 ⊗ₜ[k] left k H x)) := by
  let r := ℛ k x
  let s : Coalgebra.Repr k (left k H x) _ :=
    ⟨r.index,_,_,map_repr k (left k H) x r⟩
  rw [← HopfExponent.extend_repr k (P) K s,lift_left,← CoalgHomClass.map_comp_comul_apply,
    ← HopfExponent.extend_repr k H K r]
  simp only [s,map_sum,Algebra.TensorProduct.map_tmul,TensorProduct.map_tmul,lift_left]
  rfl

theorem lift_comul_right (φ : D) :
    Algebra.TensorProduct.map (lift k K H) (lift k K H)
      (comul (R := K) (1 ⊗ₜ[k] right k H φ)) =
    comul (R := K) (lift k K H (1 ⊗ₜ[k] right k H φ)) := by
  let r := ℛ k φ
  let s : Coalgebra.Repr k (right k H φ) _ :=
    ⟨r.index,_,_,map_repr k (right k H) φ r⟩
  rw [← HopfExponent.extend_repr k (P) K s,lift_right,← CoalgHomClass.map_comp_comul_apply,
    ← dual_comul_extend k K H φ r]
  simp only [s,map_sum,Algebra.TensorProduct.map_tmul,TensorProduct.map_tmul,lift_right]
  rfl

theorem lift_counit_left (x : H) :
    counit (R := K) (lift k K H (1 ⊗ₜ[k] left k H x)) =
      counit (R := K) (1 ⊗ₜ[k] left k H x : K ⊗[k] P) := by
  rw [lift_left,CoalgHomClass.counit_comp_apply]
  change counit (R := k) x • (1 : K) = counit (R := k) (left k H x) • (1 : K)
  rw [CoalgHomClass.counit_comp_apply]

theorem lift_counit_right (φ : D) :
    counit (R := K) (lift k K H (1 ⊗ₜ[k] right k H φ)) =
      counit (R := K) (1 ⊗ₜ[k] right k H φ : K ⊗[k] P) := by
  rw [lift_right,CoalgHomClass.counit_comp_apply,dualCop_counit,
    Algebra.TensorProduct.one_def,extend_eval,one_mul]
  change _ = counit (R := k) (right k H φ) • (1 : K)
  rw [CoalgHomClass.counit_comp_apply,dualCop_counit,Algebra.algebraMap_eq_smul_one]

def comparison : K ⊗[k] P →ₐc[K] Q where
  __ := (lift k K H).toLinearMap
  map_one' := map_one (lift k K H)
  map_mul' := map_mul (lift k K H)
  counit_comp := by
    apply (sourceBasis k K H (Module.finBasis k H)).ext
    rintro ⟨i,j⟩
    change counit (R := K) (lift k K H _) = counit (R := K) _
    rw [sourceBasis_apply,map_mul,Bialgebra.counit_mul,Bialgebra.counit_mul,
      lift_counit_left,lift_counit_right]
  map_comp_comul := by
    apply (sourceBasis k K H (Module.finBasis k H)).ext
    rintro ⟨i,j⟩
    change Algebra.TensorProduct.map (lift k K H) (lift k K H) (comul (R := K) _) =
      comul (R := K) (lift k K H _)
    rw [sourceBasis_apply,Bialgebra.comul_mul,map_mul,map_mul,Bialgebra.comul_mul,
      lift_comul_left,lift_comul_right]

/-- Extension of scalars commutes with the generators-and-relations double. -/
def equiv : K ⊗[k] P ≃ₐc[K] Presented K (A) :=
  (BialgEquiv.ofBijective (comparison k K H) (lift_bijective k K H)).trans
    (doubleEquiv K (A)).symm

theorem equiv_left (a : H) :
    equiv k K H (1 ⊗ₜ[k] left k H a) = left K (A) (1 ⊗ₜ[k] a) :=
  congrArg (doubleEquiv K (A)).symm (lift_left k K H a)

theorem equiv_right (φ : D) :
    equiv k K H (1 ⊗ₜ[k] right k H φ) = right K (A) (extend k K H φ) :=
  congrArg (doubleEquiv K (A)).symm (lift_right k K H φ)

end CatLib.QuantumDouble.Scalar
