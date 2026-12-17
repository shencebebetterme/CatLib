/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.Filtration
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Contraction
import Mathlib.Tactic.NoncommRing

/-! # The Casimir element -/

@[expose] public section

namespace CatLib.LieTheory

open Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]

/-- Multiply the two tensor factors in the universal enveloping algebra, in order. -/
noncomputable def envelopingProduct : L ⊗[K] L →ₗ[K] UniversalEnvelopingAlgebra K L :=
  let u := (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap
  TensorProduct.lift ((LinearMap.mul K _).compl₁₂ u u)

@[simp] theorem envelopingProduct_tmul (x y : L) :
    envelopingProduct (x ⊗ₜ[K] y) =
      UniversalEnvelopingAlgebra.ι K x * UniversalEnvelopingAlgebra.ι K y := rfl

/-- In degree two, symmetrization averages the two orders of multiplication.
For a tensor fixed by exchange, the result is simply its ordered product. -/
theorem quadraticSymmetrization_eq_product [CharZero K] (t : L ⊗[K] L)
    (hs : TensorProduct.comm K L L t = t) :
    (2 : K)⁻¹ • (envelopingProduct t +
      envelopingProduct (TensorProduct.comm K L L t)) = envelopingProduct t := by
  rw [hs, ← two_smul K, inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)]

/-- For a finite basis `b` of `L` and a nondegenerate bilinear form `B`, sum the
products of corresponding basis and dual-basis vectors in the universal enveloping algebra.
Kirillov 6.15 uses this expression with a symmetric invariant form. -/
noncomputable def casimirOfBasis (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (b : Module.Basis ι K L) : UniversalEnvelopingAlgebra K L :=
  ∑ i, UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (B.dualBasis hB b i)

/-- Scaling a nondegenerate form rescales its Casimir by the inverse factor. -/
theorem smul_casimirOfBasis (c : K) (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (hcB : (c • B).Nondegenerate) (b : Basis ι K L) :
    c • casimirOfBasis (c • B) hcB b = casimirOfBasis B hB b := by
  have dual (i : ι) : c • (c • B).dualBasis hcB b i = B.dualBasis hB b i := by
    apply (B.dualBasis hB b).ext_elem_iff.mpr
    intro j
    rw [LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
      LinearMap.BilinForm.apply_dualBasis_left]
    simpa only [map_smul, LinearMap.smul_apply] using
      LinearMap.BilinForm.apply_dualBasis_left hcB b i j
  simp only [casimirOfBasis, Finset.smul_sum, ← mul_smul_comm,
    ← map_smul, dual]

omit [DecidableEq ι] in
/-- For a finite basis `b`, the sum of its dual-basis tensors acts as the identity on
`L`. Applying this to two bases shows that the tensor itself is independent of the basis. -/
private theorem dualBasisTensor_identity (b : Basis ι K L) :
    dualTensorHom K L L (∑ i, b.coord i ⊗ₜ[K] b i) = LinearMap.id := by
  ext x
  simpa only [map_sum, LinearMap.sum_apply, dualTensorHom_apply, Basis.coord_apply,
    LinearMap.id_apply] using b.sum_repr x

/-- Contracting any bilinear map against the inverse form is basis independent. -/
theorem dualBasis_contraction_eq {κ U : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup U] [Module K U] (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (b : Basis ι K L) (c : Basis κ K L) (F : L →ₗ[K] L →ₗ[K] U) :
    ∑ i, F (b i) (B.dualBasis hB b i) = ∑ j, F (c j) (B.dualBasis hB c j) := by
  have := b.finiteDimensional_of_finite
  have tensorEq : (∑ i, b.coord i ⊗ₜ[K] b i) = ∑ j, c.coord j ⊗ₜ[K] c j := by
    apply (dualTensorHomEquivOfBasis b).injective
    change dualTensorHom K L L _ = dualTensorHom K L L _
    rw [dualBasisTensor_identity, dualBasisTensor_identity]
  let evaluate := TensorProduct.lift (F.flip ∘ₗ (B.toDual hB).symm.toLinearMap)
  simpa [evaluate, LinearMap.BilinForm.dualBasis] using congrArg evaluate tensorEq

/-- The quadratic Casimir expression determined by `B` is the same for any two finite
bases `b` and `c` of `L`. Only nondegeneracy of `B` is needed for this equality. -/
theorem casimirOfBasis_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (b : Basis ι K L) (c : Basis κ K L) :
    casimirOfBasis B hB b = casimirOfBasis B hB c := by
  let u := (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap
  exact dualBasis_contraction_eq B hB b c
    ((LinearMap.mul K (UniversalEnvelopingAlgebra K L)).compl₁₂ u u)

/-- For a bilinear map `F`, contraction against a basis `b` and its `B`-dual transports
the endomorphism `D` from the second leg to the first with a minus sign when `D` is skew for `B`. -/
theorem dualBasis_contraction_skew {U : Type*} [AddCommGroup U] [Module K U]
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (b : Basis ι K L)
    (F : L →ₗ[K] L →ₗ[K] U) (D : L →ₗ[K] L) (hD : ∀ u v, B (D u) v = -B u (D v)) :
    ∑ i, F (b i) (D (B.dualBasis hB b i)) = -∑ j, F (D (b j)) (B.dualBasis hB b j) := by
  let d := B.dualBasis hB b
  have := b.finiteDimensional_of_finite
  have coord (i j : ι) : d.repr (D (d i)) j = - b.repr (D (b j)) i := by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, hD]
    simp [d, LinearMap.BilinForm.dualBasis, Basis.coe_dualBasis]
  have expand (G : L →ₗ[K] U) (c : Basis ι K L) (v : L) :
      G v = ∑ i, c.repr v i • G (c i) := by
    simpa only [map_sum, map_smul] using congrArg G (c.sum_repr v).symm
  calc
    ∑ i, F (b i) (D (d i)) = ∑ i, ∑ j, d.repr (D (d i)) j • F (b i) (d j) := by
      exact Finset.sum_congr rfl fun i _ ↦ expand (F (b i)) d _
    _ = -∑ j, ∑ i, b.repr (D (b j)) i • F (b i) (d j) := by
      rw [Finset.sum_comm]
      simp only [coord, neg_smul, Finset.sum_neg_distrib]
    _ = -∑ j, F (D (b j)) (d j) := by
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ (expand (F.flip (d j)) b _).symm

/-- For a nondegenerate invariant bilinear form `B` on `L`, the Casimir computed with
`b` belongs to the center of the universal enveloping algebra. -/
theorem casimirOfBasis_mem_center (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hInv : B.lieInvariant L) (b : Basis ι K L) :
    casimirOfBasis B hB b ∈ Subring.center (UniversalEnvelopingAlgebra K L) := by
  rw [enveloping_mem_center_iff]
  intro x
  let u := UniversalEnvelopingAlgebra.ι K (L := L)
  let F := (LinearMap.mul K (UniversalEnvelopingAlgebra K L)).compl₁₂ u.toLinearMap u.toLinearMap
  let d := B.dualBasis hB b
  have leibniz (y z : L) : ⁅u x, u y * u z⁆ = F ⁅x, y⁆ z + F y ⁅x, z⁆ := by
    change ⁅u x, u y * u z⁆ = u ⁅x, y⁆ * u z + u y * u ⁅x, z⁆
    rw [u.map_lie, u.map_lie]
    simp only [Ring.lie_def]
    noncomm_ring
  change ⁅u x, ∑ i, u (b i) * u (d i)⁆ = 0
  simp only [lie_sum, leibniz, Finset.sum_add_distrib]
  have cancel : (∑ i, F (b i) ⁅x, d i⁆) = -∑ j, F ⁅x, b j⁆ (d j) :=
    dualBasis_contraction_skew B hB b F (LieAlgebra.ad K L x) (hInv x)
  rw [cancel, add_neg_cancel]

end CatLib.LieTheory
