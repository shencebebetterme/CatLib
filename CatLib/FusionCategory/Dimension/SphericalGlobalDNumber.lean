/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:59:49 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.NumberTheory.OstrikDNumber
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Dimension.GaloisDimension

/-! # Spherical global dimensions by central induction -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CatLib FusionCenter CharacterProjector
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Central induction realizes each conjugate quotient of the spherical global
dimension as the pivotal dimension of a projector image. -/
theorem sphericalGlobalDimension_galois_quotient_dimension
    (p : PivotalStructure C) (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
    ∃ Y : C, D / σ D = pivotalDimension ℂ p Y := by
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  let χ := σ.toRingEquiv.toRingHom.comp (pivotalCharacter p)
  have value : codegree χ = σ D := by simp [χ,D,codegree]
  have dual (i : SimpleClass C) : χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep) := by
    simp only [χ,RingHom.comp_apply,pivotalCharacter_of]
    exact congrArg σ (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)
  have ne : codegree χ ≠ 0 := value.trans_ne ((_root_.map_ne_zero _).mpr (sphericalGlobalDimension_ne_zero p hs))
  obtain ⟨Y,hY⟩ := quotient_is_dimension p χ dual hs ne
  change D / codegree χ = _ at hY
  exact ⟨Y, (congrArg (D / ·) value.symm).trans hY⟩

/-- The spherical global dimension generates a Galois-invariant principal ideal. -/
theorem sphericalGlobalDimension_isDNumber (p : PivotalStructure C) (hs : p.IsSpherical) :
    IsDNumber (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) := by
  apply (isDNumber_iff_integral_ratios (IsIntegral.sum _ fun i _ =>
    (pivotalDimension_isIntegral ℂ p i.rep).pow 2)).mpr
  intro σ
  obtain ⟨Y,hY⟩ := sphericalGlobalDimension_galois_quotient_dimension p hs σ
  exact hY ▸ pivotalDimension_isIntegral ℂ p Y

end CatLib
