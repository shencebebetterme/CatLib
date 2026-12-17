/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:02:27 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleCharacters
public import Mathlib.LinearAlgebra.Contraction

/-! # Traces of maps on products and Hom spaces

The two trace identities used to compute characters of graded Hom spaces
separate the fixed degrees of a permutation from the action on each fibre.
-/

@[expose] public section
noncomputable section

namespace CatLib
open scoped TensorProduct

variable {k : Type*} [Field k]

/-- Only diagonal blocks contribute to the trace on a finite product,
`tr(T) = ∑ i, tr(prᵢ ∘ T ∘ inᵢ)`. -/
theorem trace_pi_blocks {ι : Type*} [DecidableEq ι] [Fintype ι] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
    (T : Module.End k ((i : ι) → V i)) :
    LinearMap.trace k _ T = ∑ i, LinearMap.trace k (V i)
      ((LinearMap.proj i) ∘ₗ (T ∘ₗ LinearMap.single k V i)) := by
  have e : ∑ i, (LinearMap.single k V i) ∘ₗ (LinearMap.proj i) = LinearMap.id :=
    LinearMap.lsum_single k V k
  calc
    _ = LinearMap.trace k _ (T ∘ₗ ∑ i, (LinearMap.single k V i) ∘ₗ (LinearMap.proj i)) := by
      rw [e, LinearMap.comp_id]
    _ = _ := by
      have aux : T ∘ₗ ∑ i, (LinearMap.single k V i) ∘ₗ (LinearMap.proj i) =
          ∑ i, T ∘ₗ ((LinearMap.single k V i) ∘ₗ (LinearMap.proj i)) := by
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      rw [aux, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']

/-- Compute `tr(T)` from the coefficients of the standard basis vectors `δᵢ`. -/
theorem trace_pi_single {ι : Type*} [DecidableEq ι] [Fintype ι]
    (T : Module.End k (ι → k)) :
    LinearMap.trace k _ T = ∑ i, T (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k ι)]
  simp [Matrix.trace]

/-- The endomorphism `u ↦ g ∘ u ∘ f` of `Hom(V,W)` has trace `tr(f) tr(g)`.
The identification `V* ⊗ W ≃ Hom(V,W)` carries this map to `fᵀ ⊗ g`. -/
theorem trace_hom_composition {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V] [Module.Finite k W]
    (f : Module.End k V) (g : Module.End k W) (T : Module.End k (V →ₗ[k] W))
    (e : ∀ (u : V →ₗ[k] W) (v : V), T u v = g (u (f v))) :
    LinearMap.trace k _ T = LinearMap.trace k _ f * LinearMap.trace k _ g := by
  rw [← LinearMap.trace_transpose' f, ← LinearMap.trace_tensorProduct']
  symm
  refine trace_of_intertwiner (K := k) (V := Module.Dual k V ⊗[k] W)
    (W := V →ₗ[k] W) (dualTensorHomEquiv k V W) _ _ ?_
  intro t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul φ w =>
    apply LinearMap.ext
    intro v
    rw [e, TensorProduct.map_tmul, dualTensorHomEquiv_tmul,
      dualTensorHomEquiv_tmul, map_smul]
    rfl

end CatLib
