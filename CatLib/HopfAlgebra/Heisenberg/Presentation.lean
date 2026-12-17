/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:44:22 +08:00
-/
module

public import CatLib.HopfAlgebra.Heisenberg.DualAlgebra
public import CatLib.HopfAlgebra.Smash.Presentation

/-! # The Heisenberg double as a smash product (EGNO 7.10.7)

The regular action of the convolution algebra and right translations give
a presentation of the endomorphism algebra. The normal form is the
canonical linear equivalence used to construct the Heisenberg double.
-/

@[expose] public section
noncomputable section
namespace CatLib.HeisenbergDouble

open CategoryTheory MonoidalCategory WithConv FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap MonObj

variable (k H : Type*) [Field k] [Ring H]

/-- The left regular action of the convolution algebra, on the ordinary dual. -/
def convolutionLeft [Bialgebra k H] :
    WithConv (Module.Dual k H) →ₐ[k] Module.End k (Module.Dual k H) :=
  ((WithConv.linearEquiv k (H →ₗ[k] k)).conjAlgEquiv k).toAlgHom.comp
    (Algebra.lmul k (WithConv (H →ₗ[k] k)))

theorem convolutionLeft_apply [Bialgebra k H] (φ : WithConv (Module.Dual k H))
    (ψ : Module.Dual k H) : convolutionLeft k H φ ψ = (φ * toConv ψ).ofConv := rfl

variable [HopfAlgebra k H] [FiniteDimensional k H]

/-- The canonical inclusion of the convolution algebra in the double. -/
def includeDual : WithConv (Module.Dual k H) →ₐ[k] HeisenbergDouble k H :=
  (endEquiv k H).symm.toAlgHom.comp (convolutionLeft k H)

/-- The canonical inclusion of the Hopf algebra in the double. -/
def includeHopf : H →ₐ[k] HeisenbergDouble k H :=
  (endEquiv k H).symm.toAlgHom.comp (rightTranslation k H)

/-- The two inclusions multiply in this order to the elementary tensor. -/
theorem includeDual_mul_includeHopf (φ : WithConv (Module.Dual k H)) (h : H) :
    includeDual k H φ * includeHopf k H h = tmul φ.ofConv h := by
  apply (endEquiv k H).injective
  rw [map_mul]
  change endEquiv k H ((endEquiv k H).symm (convolutionLeft k H φ)) *
    endEquiv k H ((endEquiv k H).symm (rightTranslation k H h)) = _
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact LinearMap.ext fun ψ => (endEquiv_tmul k H φ.ofConv h ψ).symm

theorem includeDual_eq_tmul (φ : WithConv (Module.Dual k H)) :
    includeDual k H φ = tmul φ.ofConv 1 := by
  simpa only [map_one, mul_one] using includeDual_mul_includeHopf k H φ 1

theorem includeHopf_eq_tmul (h : H) :
    includeHopf k H h = tmul (Coalgebra.counit (R := k)) h := by
  have e := includeDual_mul_includeHopf k H 1 h
  rw [map_one, one_mul] at e
  exact e

/-- The endomorphism algebra is the smash product of the internal dual
algebra by the right translation action. -/
def presentation :
    SmashProductPresentation (dualAlgebra k H) (Module.End k (Module.Dual k H)) where
  left := (convolutionLeft k H).toLinearMap ∘ₗ
    (WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ (dualEquiv k H).toLinearMap
  right := rightTranslation k H
  left_one := by
    change convolutionLeft k H (toConv (dualEquiv k H (η[dualAlgebra k H].hom.hom (1 : k)))) = 1
    rw [dualEquiv_one, show toConv (Coalgebra.counit (R := k) (A := H)) = 1 from rfl, map_one]
  left_mul x y := by
    change convolutionLeft k H
      (toConv (dualEquiv k H (μ[dualAlgebra k H].hom.hom (x ⊗ₜ[k] y)))) = _
    rw [dualEquiv_mul, WithConv.toConv_ofConv, map_mul]
    rfl
  cross h a _ r := by
    apply LinearMap.ext
    intro φ
    rw [LinearMap.sum_apply]
    change ((toConv (dualEquiv k H a) * toConv φ).ofConv.comp (LinearMap.mulRight k h)) =
      ∑ i ∈ r.index, (toConv (dualEquiv k H ((dualAlgebra k H).ρ (r.left i) a)) *
        toConv (φ.comp (LinearMap.mulRight k (r.right i)))).ofConv
    simpa only [WithConv.ofConv_toConv, WithConv.ofConv_sum, dualEquiv_action] using
      congrArg WithConv.ofConv (translate_mul k H h (dualEquiv k H a) φ r)
  normal := ((dualEquiv k H).rTensor H).trans (tensorEndEquiv k H)
  normal_tmul x h := by
    apply LinearMap.ext
    intro φ
    exact tensorEndEquiv_tmul k H (dualEquiv k H x) h φ

theorem presentation_left_apply (x : (dualAlgebra k H).V) (φ : Module.Dual k H) :
    (presentation k H).left x φ = (toConv (dualEquiv k H x) * toConv φ).ofConv := rfl

theorem presentation_right_apply (h : H) (φ : Module.Dual k H) :
    (presentation k H).right h φ = φ.comp (LinearMap.mulRight k h) := rfl

end CatLib.HeisenbergDouble
