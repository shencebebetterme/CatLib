/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Comodule maps are the linear maps that commute with the action of the linear functionals.
-/
public import CatLib.HopfAlgebra.Comodule.Exact
public import CatLib.HopfAlgebra.Comodule.FunctionalAction
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section
/-! # Comodule maps and the action of the linear functionals -/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

section Separation

omit [Coalgebra k A] in
/-- The linear functionals on a vector space separate its points. -/
theorem eq_zero_of_forall_dual_apply_eq_zero (a : A) (h : ∀ φ : A →ₗ[k] k, φ a = 0) : a = 0 := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup k
  exact (Module.forall_dual_apply_eq_zero_iff k a).1 h

omit [Coalgebra k A] in
/-- An element of `V ⊗ A` that is killed by `id ⊗ φ` for every linear functional `φ` on `A` is
zero. -/
theorem eq_zero_of_forall_rid_lTensor_eq_zero {V : Type*} [AddCommGroup V] [Module k V]
    (t : V ⊗[k] A) (h : ∀ φ : A →ₗ[k] k, φ.lTensor V t = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  have key : ∀ (φ : A →ₗ[k] k) (s : V ⊗[k] A) (i : Module.Basis.ofVectorSpaceIndex k V),
      TensorProduct.equivFinsuppOfBasisLeft b (φ.lTensor V s) i =
        φ (TensorProduct.equivFinsuppOfBasisLeft b s i) := by
    intro φ s i
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul v a =>
      rw [LinearMap.lTensor_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add x y hx hy =>
      rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, map_add]
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  refine eq_zero_of_forall_dual_apply_eq_zero (k := k) _ fun φ => ?_
  rw [← key, h, map_zero, Finsupp.zero_apply]

end Separation

section ActComm

omit [Coalgebra k A] in
/-- Applying a functional to the second factor and then a linear map to the first is the same
as doing it in the other order. -/
theorem rid_lTensor_rTensor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) (φ : A →ₗ[k] k) (t : V ⊗[k] A) :
    TensorProduct.rid k W (φ.lTensor W (f.rTensor A t)) =
      f (TensorProduct.rid k V (φ.lTensor V t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v a =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A linear map between comodules that commutes with the action of every linear functional on
the coalgebra is a map of comodules. -/
theorem mem_homSubmodule_of_forall_act_comm {M N : FDComod k A} (f : M →ₗ[k] N)
    (h : ∀ φ : A →ₗ[k] k, f ∘ₗ act φ M = act φ N ∘ₗ f) : f ∈ homSubmodule M N := by
  rw [mem_homSubmodule]
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero]
  refine eq_zero_of_forall_rid_lTensor_eq_zero _ fun φ => ?_
  rw [map_sub, sub_eq_zero]
  apply (TensorProduct.rid k N).injective
  rw [rid_lTensor_rTensor, ← act_apply, ← act_apply, ← LinearMap.comp_apply, ← h,
    LinearMap.comp_apply]

end ActComm

section Stable

variable (N : FDComod k A) (W : Submodule k N)

omit [Coalgebra k A] in
/-- Over a field, an element of `V ⊗ P` whose image in `(V / W) ⊗ P` is zero comes from
`W ⊗ P`. -/
theorem mem_range_rTensor_subtype {V : Type*} [AddCommGroup V] [Module k V] (W : Submodule k V)
    (P : Type*) [AddCommMonoid P] [Module k P] {t : V ⊗[k] P} (ht : W.mkQ.rTensor P t = 0) :
    t ∈ LinearMap.range (W.subtype.rTensor P) := by
  have h := mem_range_rTensor_subtype_ker P W.mkQ ht
  rwa [Submodule.ker_mkQ] at h

end Stable

end FDComod
