/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:20:01 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Weak.Reconstruction

/-! Check the original hypotheses without any chosen splitting, and
specialize the bimodule formulation to an ordinary strong monoidal functor. -/

open CategoryTheory MonoidalCategory Limits CatLib FiberEnd FiberEnd.Weak
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false

universe w
variable {k R : Type w} [Field k] [Ring R] [Algebra k R] {C : Type*}
    [Category* C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k)

section Ordinary
variable [F.Monoidal]
open Functor.Monoidal Functor.LaxMonoidal

/-- Over the scalar base the universal comparison is just the tensor isomorphism. -/
example : BimoduleTensor k F := by
  let L := Algebra.ofId k (End F)
  let R' : kᵐᵒᵖ →ₐ[k] End F := AlgHom.opComm (Algebra.ofId k (End F)ᵐᵒᵖ)
  have r (a : k) : R' (.op a) = L a := rfl
  have l (a : k) (X : C) (x : F.obj X) : ((L a).asHom.app X).hom x = a • x := by
    change ((algebraMap k (End F) a).asHom.app X).hom x = _
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  refine {
    unit := (εIso F).toLinearEquiv
    one := rfl
    left := L
    right := R'
    commute := fun a b => ?_
    left_unit := fun a b => ?_
    right_unit := fun a b => ?_
    left_mul := fun a x y => ?_
    right_mul := fun a x y => ?_
    balance := fun a x y => ?_
    surjective := fun X Y => (μIso F X Y).toLinearEquiv.surjective
    lift := fun {X Y V} _ _ b _ => ?_ }
  · rw [r]
    exact Algebra.commutes _ _
  · rw [l, ← map_smul, smul_eq_mul]
  · rw [r, l, ← map_smul, smul_eq_mul, mul_comm]
  · rw [l, l, fiberMul, fiberMul, ← TensorProduct.smul_tmul', map_smul]
  · rw [r, l, l, fiberMul, fiberMul, TensorProduct.tmul_smul, map_smul]
  · rw [r, l, l, fiberMul, fiberMul, TensorProduct.smul_tmul]
  · refine ⟨b.comp (μIso F X Y).inv.hom, LinearMap.ext fun x => ?_⟩
    exact congrArg b ((μIso F X Y).toLinearEquiv.symm_apply_apply x)

end Ordinary

section General
variable [F.LaxMonoidal] [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, FiniteDimensional k (F.obj X)] [F.Faithful] [RigidCategory C]
    [IsAlgClosed k] [IsSemisimpleRing R] [FiniteDimensional k R]

example (B : BimoduleTensor R F) :
    ∃ (_ : Coalgebra k (End F)) (S : End F →ₗ[k] End F), IsWeakHopfAlgebra k (End F) S ∧
      LinearMap.range (WeakBialgebra.target k (End F)) = B.base.toSubmodule ∧
      Nonempty (R ≃ₐ[k] B.base) := by
  obtain ⟨c, S, h, _, ht, _⟩ := B.reconstruction
  exact ⟨c, S, h, ht, ⟨B.baseEquiv⟩⟩

end General

#print axioms BimoduleTensor.projector_balance
#print axioms BimoduleTensor.split_μ
#print axioms BimoduleTensor.oplax
#print axioms BimoduleTensor.isSeparableFrobenius
#print axioms FiberEnd.Weak.isWeakBialgebra
#print axioms BimoduleTensor.baseEquiv
#print axioms BimoduleTensor.target_range
#print axioms BimoduleTensor.unit_action
#print axioms BimoduleTensor.weakHopf_of_system
#print axioms BimoduleTensor.reconstruction
