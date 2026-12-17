/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:00:29 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Duality
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! # Sewing a finite family of perfect pairings

The global copairing for the two opposite occurrences of each
tetrahedron can be defined without coordinates. Its expansion in
arbitrary local bases is precisely the sum over complete states in
Douglas–Reutter, §3.3, Definition 3.3.7.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open scoped TensorProduct
open PiTensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type*} [Field k] [Fintype ι] {U V : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (U i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (U i)] (p : ∀ i, V i →ₗ[k] U i →ₗ[k] k)
    [∀ i, (p i).IsPerfPair]

/-- Identify the product of the negative spaces with the dual of
the product of positive spaces. -/
def productDual : (⨂[k] i, V i) ≃ₗ[k] Module.Dual k (⨂[k] i, U i) :=
  (PiTensorProduct.congr fun i => (p i).toPerfPair).trans dualDistribEquiv

/-- On decomposable tensors the global pairing is the product of
the local pairings `p i`. -/
theorem productDual_apply (v : ∀ i, V i) (u : ∀ i, U i) :
    productDual p (tprod k v) (tprod k u) = ∏ i, p i (v i) (u i) := by
  unfold productDual
  rw [LinearEquiv.trans_apply, congr_tprod]
  exact dualDistrib_apply _ _

instance productPerfect : (productDual p).toLinearMap.IsPerfPair :=
  LinearMap.IsPerfPair.of_bijective _ (productDual p).bijective

/-- Global copairing with all positive legs first, then all negative ones. -/
def productCup : (⨂[k] i, U i) ⊗[k] (⨂[k] i, V i) :=
  cup (productDual p).toLinearMap

variable {κ : ι → Type*} (b : ∀ i, Module.Basis (κ i) k (U i))

/-- The tensor of local dual coordinates is the global dual coordinate. -/
theorem productDual_coord (a : ∀ i, κ i) :
    productDual p (⨂ₜ[k] i, (p i).toPerfPair.symm ((b i).coord (a i))) =
      (Basis.piTensorProduct b).coord a := by
  apply PiTensorProduct.ext
  ext u
  change productDual p (⨂ₜ[k] i, (p i).toPerfPair.symm ((b i).coord (a i))) (tprod k u) =
    (Basis.piTensorProduct b).coord a (tprod k u)
  rw [productDual_apply]
  simp only [LinearMap.apply_symm_toPerfPair_self]
  exact (Basis.piTensorProduct_repr_tprod_apply b u a).symm

/-- Expanding the canonical state in arbitrary local bases gives a
single sum over all assignments of a basis vector to each tetrahedron. -/
theorem productCup_eq_sum [DecidableEq ι] [∀ i, Fintype (κ i)] :
    productCup p = ∑ a : ∀ i, κ i, (⨂ₜ[k] i, b i (a i)) ⊗ₜ[k]
      (⨂ₜ[k] i, (p i).toPerfPair.symm ((b i).coord (a i))) := by
  rw [productCup, cup_eq_sum _ (Basis.piTensorProduct b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Basis.piTensorProduct_apply, ← productDual_coord p b a]
  congr 1
  apply (productDual p).toLinearMap.toPerfPair.injective
  rw [LinearEquiv.apply_symm_apply]
  rfl

end CatLib.TwoCategory.StateSum.TenJ
