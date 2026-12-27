/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, YangBaxter/PartialTrace, Lemmas/YangBaxter/PartialTrace, Lemmas/YangBaxter/PartialTraceBasis.
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

@[expose] public section

/-!
# Partial trace over the second tensor factor

For finite free modules `W` and `V` over a commutative ring `k`, every endomorphism of `W ⊗ V`
is a sum of tensor products `f ⊗ g` of endomorphisms. The partial trace over the second factor
is the linear map `End (W ⊗ V) → End W` with `f ⊗ g ↦ tr g • f`.

## Main definitions

* `CatLib.YangBaxter.endTensorEndAlgEquiv`: the algebra isomorphism `End W ⊗ End V ≃ End (W ⊗ V)`.
* `CatLib.YangBaxter.partialTraceRight`: the partial trace `End (W ⊗ V) → End W`.

Its values and first properties are in `CatLib.LinearAlgebra.YangBaxter.PartialTrace`.
-/

open TensorProduct

namespace CatLib.YangBaxter

variable (k : Type*) [CommRing k] (W V : Type*) [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V] [Module.Free k W] [Module.Finite k W] [Module.Free k V] [Module.Finite k V]

/-- The canonical isomorphism of algebras `End W ⊗ End V ≃ End (W ⊗ V)` for finite free modules
`W` and `V`; it sends `f ⊗ₜ g` to the tensor product of maps `TensorProduct.map f g`. -/
noncomputable def endTensorEndAlgEquiv :
    (Module.End k W ⊗[k] Module.End k V) ≃ₐ[k] Module.End k (W ⊗[k] V) :=
  AlgEquiv.ofBijective
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := W) (N := V)) (by
      have h : ⇑(Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := W) (N := V)) =
          ⇑(homTensorHomEquiv k W V W V) := by
        funext x
        induction x using TensorProduct.inductionOn with
        | tmul f g => simp [Module.endTensorEndAlgHom_apply]; rfl
        | add x y hx hy => simp [hx, hy]
      rw [h]
      exact (homTensorHomEquiv k W V W V).bijective)

/-- The partial trace over the second tensor factor: the linear map
`End (W ⊗ V) → End W` that sends a tensor product of maps `f ⊗ g` to `tr g • f`, for finite free
modules `W` and `V` over a commutative ring. It is the composite of the inverse of
`endTensorEndAlgEquiv`, of `id ⊗ tr : End W ⊗ End V → End W ⊗ k`, and of the identification
`End W ⊗ k ≃ End W`. With `W` a tensor power `V^{⊗ (m - 1)}` this is the map
`Tr_m : End (V^{⊗ m}) → End (V^{⊗ (m - 1)})` contracting the last upper index with the last
lower index of a matrix.

See more: murakami-intro-volume-conjecture p.4
Convention: the source's Tr_k on End(V^{⊗k}) is this map for W = V^{⊗(k-1)}, through V^{⊗(k-1)} ⊗ V ≃ V^{⊗k}; Tr_2 is the case W = V; finite free modules over a commutative ring replace finite-dimensional complex vector spaces. -/
noncomputable def partialTraceRight : Module.End k (W ⊗[k] V) →ₗ[k] Module.End k W :=
  (TensorProduct.rid k (Module.End k W)).toLinearMap ∘ₗ
    LinearMap.lTensor (Module.End k W) (LinearMap.trace k V) ∘ₗ
      (endTensorEndAlgEquiv k W V).symm.toLinearMap

end CatLib.YangBaxter

/-!
# Lemmas on the partial trace

Values of `CatLib.YangBaxter.partialTraceRight` on tensor products of maps, an induction principle for
endomorphisms of a tensor product of finite free modules, and the standard properties of the
partial trace: compatibility with the full trace, linearity over the first factor, cyclicity in
the second factor, its matrix, and compatibility with an extra tensor factor on the left.
-/

open TensorProduct

namespace CatLib.YangBaxter

variable {k : Type*} [CommRing k] {W V : Type*} [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V] [Module.Free k W] [Module.Finite k W] [Module.Free k V] [Module.Finite k V]

/-- `endTensorEndAlgEquiv` sends a pure tensor `f ⊗ₜ g` to the tensor product of maps. -/
@[simp]
theorem endTensorEndAlgEquiv_tmul (f : Module.End k W) (g : Module.End k V) :
    endTensorEndAlgEquiv k W V (f ⊗ₜ[k] g) = TensorProduct.map f g :=
  rfl

/-- The inverse of `endTensorEndAlgEquiv` sends a tensor product of maps to a pure tensor. -/
@[simp]
theorem endTensorEndAlgEquiv_symm_map (f : Module.End k W) (g : Module.End k V) :
    (endTensorEndAlgEquiv k W V).symm (TensorProduct.map f g) = f ⊗ₜ[k] g := by
  rw [AlgEquiv.symm_apply_eq]
  rfl

/-- Induction principle for endomorphisms of a tensor product of finite free modules: a property
that holds for all tensor products of maps `f ⊗ g` and is stable under addition holds for all
endomorphisms of `W ⊗ V`. -/
theorem end_tensor_induction {P : Module.End k (W ⊗[k] V) → Prop}
    (hmap : ∀ (f : Module.End k W) (g : Module.End k V), P (TensorProduct.map f g))
    (hadd : ∀ X Y, P X → P Y → P (X + Y)) (X : Module.End k (W ⊗[k] V)) : P X := by
  obtain ⟨x, rfl⟩ := (endTensorEndAlgEquiv k W V).surjective X
  induction x using TensorProduct.inductionOn with
  | tmul f g => exact hmap f g
  | add x y hx hy =>
    rw [map_add]
    exact hadd _ _ hx hy

/-- Two linear maps out of `End (W ⊗ V)` that agree on all tensor products of maps are equal. -/
theorem end_tensor_hom_ext {M : Type*} [AddCommGroup M] [Module k M]
    {φ ψ : Module.End k (W ⊗[k] V) →ₗ[k] M}
    (h : ∀ (f : Module.End k W) (g : Module.End k V),
      φ (TensorProduct.map f g) = ψ (TensorProduct.map f g)) : φ = ψ := by
  ext X
  induction X using end_tensor_induction with
  | hmap f g => exact h f g
  | hadd X Y hX hY => rw [map_add, map_add, hX, hY]

/-- The partial trace of a tensor product of maps: `Tr₂ (f ⊗ g) = tr g • f`. -/
@[simp]
theorem partialTraceRight_map (f : Module.End k W) (g : Module.End k V) :
    partialTraceRight k W V (TensorProduct.map f g) = LinearMap.trace k V g • f := by
  simp [partialTraceRight]

/-- The partial trace of `id ⊗ g` is `tr g • id`. -/
theorem partialTraceRight_lTensor (g : Module.End k V) :
    partialTraceRight k W V (LinearMap.lTensor W g) = LinearMap.trace k V g • LinearMap.id := by
  rw [LinearMap.lTensor, partialTraceRight_map]

/-- The partial trace of the identity of `W ⊗ V` is `rank V • id`. -/
theorem partialTraceRight_one :
    partialTraceRight k W V 1 = (Module.finrank k V : k) • (1 : Module.End k W) := by
  have h : (1 : Module.End k (W ⊗[k] V)) = TensorProduct.map LinearMap.id LinearMap.id := by
    rw [TensorProduct.map_id]
    rfl
  rw [h, partialTraceRight_map, LinearMap.trace_id]
  rfl

/-- Taking the trace after the partial trace gives the trace on `W ⊗ V`. -/
theorem trace_partialTraceRight (X : Module.End k (W ⊗[k] V)) :
    LinearMap.trace k W (partialTraceRight k W V X) = LinearMap.trace k (W ⊗[k] V) X := by
  induction X using end_tensor_induction with
  | hmap f g =>
    rw [partialTraceRight_map, map_smul, LinearMap.trace_tensorProduct', smul_eq_mul, mul_comm]
  | hadd X Y hX hY => rw [map_add, map_add, map_add, hX, hY]

/-- The partial trace is linear over endomorphisms of the first factor, on the left:
`Tr₂ ((f ⊗ id) ∘ X) = f ∘ Tr₂ X`. -/
theorem partialTraceRight_rTensor_mul (f : Module.End k W) (X : Module.End k (W ⊗[k] V)) :
    partialTraceRight k W V (LinearMap.rTensor V f * X) = f * partialTraceRight k W V X := by
  induction X using end_tensor_induction with
  | hmap g h =>
    rw [LinearMap.rTensor, Module.End.mul_eq_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
      partialTraceRight_map, partialTraceRight_map, mul_smul_comm, Module.End.mul_eq_comp]
  | hadd X Y hX hY => rw [mul_add, map_add, map_add, hX, hY, mul_add]

/-- The partial trace is linear over endomorphisms of the first factor, on the right:
`Tr₂ (X ∘ (f ⊗ id)) = Tr₂ X ∘ f`. -/
theorem partialTraceRight_mul_rTensor (X : Module.End k (W ⊗[k] V)) (f : Module.End k W) :
    partialTraceRight k W V (X * LinearMap.rTensor V f) = partialTraceRight k W V X * f := by
  induction X using end_tensor_induction with
  | hmap g h =>
    rw [LinearMap.rTensor, Module.End.mul_eq_comp, ← TensorProduct.map_comp, LinearMap.comp_id,
      partialTraceRight_map, partialTraceRight_map, smul_mul_assoc, Module.End.mul_eq_comp]
  | hadd X Y hX hY => rw [add_mul, map_add, map_add, hX, hY, add_mul]

/-- The partial trace is cyclic with respect to endomorphisms of the second factor:
`Tr₂ ((id ⊗ g) ∘ X) = Tr₂ (X ∘ (id ⊗ g))`. -/
theorem partialTraceRight_lTensor_mul_comm (g : Module.End k V) (X : Module.End k (W ⊗[k] V)) :
    partialTraceRight k W V (LinearMap.lTensor W g * X) =
      partialTraceRight k W V (X * LinearMap.lTensor W g) := by
  induction X using end_tensor_induction with
  | hmap f h =>
    rw [LinearMap.lTensor, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
      partialTraceRight_map, partialTraceRight_map, LinearMap.trace_comp_comm']
  | hadd X Y hX hY => rw [mul_add, add_mul, map_add, map_add, hX, hY]

end CatLib.YangBaxter

/-!
# The partial trace in coordinates

For a basis `b` of the traced factor `V`, the partial trace of an endomorphism `X` of `W ⊗ V`
is `w ↦ ∑ j, (id ⊗ b.coord j) (X (w ⊗ b j))`; with a basis of `W` as well, the matrix of the
partial trace is obtained from the matrix of `X` by summing over the repeated index of `V`.
-/

open TensorProduct

namespace CatLib.YangBaxter

variable {k : Type*} [CommRing k] {W V : Type*} [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V] [Module.Free k W] [Module.Finite k W] [Module.Free k V] [Module.Finite k V]

/-- The partial trace in a basis `b` of the second factor: `Tr₂ X` sends `w` to the sum over `j`
of the image of `X (w ⊗ b j)` under `id ⊗ b.coord j : W ⊗ V → W ⊗ k ≃ W`. -/
theorem partialTraceRight_apply_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k V) (X : Module.End k (W ⊗[k] V)) (w : W) :
    partialTraceRight k W V X w =
      ∑ j, TensorProduct.rid k W (LinearMap.lTensor W (b.coord j) (X (w ⊗ₜ[k] b j))) := by
  induction X using end_tensor_induction with
  | hmap f g =>
    simp only [partialTraceRight_map, LinearMap.smul_apply, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply]
    rw [← Finset.sum_smul, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
    simp [LinearMap.toMatrix_apply]
  | hadd X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY, Finset.sum_add_distrib]

/-- The matrix of the partial trace: in bases `bW` of `W` and `bV` of `V`, the entry `(i, i')` of
`Tr₂ X` is the sum over `j` of the entries `((i, j), (i', j))` of `X`. -/
theorem toMatrix_partialTraceRight {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (bW : Module.Basis ι k W) (bV : Module.Basis κ k V)
    (X : Module.End k (W ⊗[k] V)) (i i' : ι) :
    LinearMap.toMatrix bW bW (partialTraceRight k W V X) i i' =
      ∑ j, LinearMap.toMatrix (bW.tensorProduct bV) (bW.tensorProduct bV) X (i, j) (i', j) := by
  induction X using end_tensor_induction with
  | hmap f g =>
    rw [partialTraceRight_map, map_smul, Matrix.smul_apply, smul_eq_mul,
      LinearMap.trace_eq_matrix_trace k bV, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.toMatrix_map, Matrix.kroneckerMap_apply, Matrix.diag_apply, mul_comm]
  | hadd X Y hX hY =>
    simp only [map_add, Matrix.add_apply, hX, hY, Finset.sum_add_distrib]

end CatLib.YangBaxter
