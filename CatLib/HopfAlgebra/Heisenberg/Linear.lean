/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:35:13 +08:00
-/
module

public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.FiniteAntipode
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-! # The Heisenberg action is a linear equivalence (EGNO 7.10.7(ii))

A tensor `φ ⊗ h` represents the rank-one map `f(x) = φ(x) h`. The transpose
of the Heisenberg action takes `x` to `∑ x₂ f(x₁)`. Precomposing with the
antipode turns this into the ordinary convolution `S ⋆ (f ∘ S)`, since
the antipode reverses the coproduct. Both operations are invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.HeisenbergDouble

open Coalgebra HopfAlgebra WithConv Module
open scoped TensorProduct RingTheory.LinearMap

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Precomposition with the antipode, viewed in the convolution algebra. -/
def precompAntipode : (H →ₗ[k] H) ≃ₗ[k] WithConv (H →ₗ[k] H) :=
  let s := LinearEquiv.ofBijective (antipode k (A := H)) (finite_antipode_bijective k H)
  (LinearEquiv.congrLeft H k s.symm).trans (WithConv.linearEquiv k _).symm

/-- The antipode is a unit in the convolution algebra, with inverse the identity map. -/
def antipodeUnit : (WithConv (H →ₗ[k] H))ˣ :=
  ⟨toConv (antipode k), toConv LinearMap.id, LinearMap.antipode_mul_id, LinearMap.id_mul_antipode⟩

/-- The invertible change of coordinates `f ↦ (x ↦ ∑ x₂ f(x₁))`. -/
def twistEnd : (H →ₗ[k] H) ≃ₗ[k] (H →ₗ[k] H) :=
  (precompAntipode k H).trans
    (((antipodeUnit k H).mulLeftLinearEquiv k _).trans (precompAntipode k H).symm)

theorem twistEnd_antipode (f : H →ₗ[k] H) (x : H) :
    twistEnd k H f (antipode k x) =
      (toConv (antipode k (A := H)) * toConv (f ∘ₗ antipode k (A := H))) x := by
  change (precompAntipode k H (twistEnd k H f)).ofConv x = _
  unfold twistEnd
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Transposition on endomorphisms of a finite-dimensional vector space. -/
def transposeEnd (k H : Type*) [Field k] [AddCommGroup H] [Module k H]
    [FiniteDimensional k H] : (H →ₗ[k] H) ≃ₗ[k] Module.End k (Module.Dual k H) :=
  LinearEquiv.ofBijective Module.Dual.transpose (by
    constructor
    · intro f g e
      exact (Module.dualMap_dualMap_eq_iff k H).mp (congrArg LinearMap.dualMap e)
    · intro F
      refine ⟨(Module.evalEquiv k H).symm.toLinearMap ∘ₗ F.dualMap ∘ₗ Module.Dual.eval k H, ?_⟩
      ext φ x
      exact Module.apply_evalEquiv_symm_apply _ _ _ _)

/-- The canonical action of `H* ⊗ H` on `H*`, as a vector-space isomorphism. -/
def tensorEndEquiv : Module.Dual k H ⊗[k] H ≃ₗ[k] Module.End k (Module.Dual k H) :=
  (dualTensorHomEquiv k H H).trans ((twistEnd k H).trans (transposeEnd k H))

/-- First translate the argument on the right by `h`, then multiply on
the left by the functional `φ` in the convolution algebra. -/
theorem tensorEndEquiv_tmul (φ : Module.Dual k H) (h : H) (ψ : Module.Dual k H) :
    tensorEndEquiv k H (φ ⊗ₜ[k] h) ψ =
      (toConv φ * toConv (ψ.comp (LinearMap.mulRight k h))).ofConv := by
  ext x
  obtain ⟨y, rfl⟩ := (finite_antipode_bijective k H).2 x
  change ψ (twistEnd k H (dualTensorHomEquiv k H H (φ ⊗ₜ[k] h)) (antipode k y)) =
    (toConv φ * toConv (ψ.comp (LinearMap.mulRight k h))) (antipode k y)
  have hd : comul (antipode k y) =
      TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k H H (comul y)) :=
    LinearMap.congr_fun comul_antipode_reverse y
  rw [twistEnd_antipode, (ℛ k y).convMul_apply, LinearMap.convMul_apply, hd, ← (ℛ k y).eq]
  simp

end CatLib.HeisenbergDouble
