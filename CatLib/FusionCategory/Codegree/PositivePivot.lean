/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:37:11 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.PositivePivot
public import CatLib.FusionCategory.Dimension.CharacterDNumber
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionCategory.Center.CharacterConstituents

/-! # Formal codegrees and positive spherical dimensions

A one-dimensional character gives an actual object whose Frobenius–Perron
dimension is the quotient of global dimension by the formal codegree.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem PivotalStructure.fpDim_of_simples (p : PivotalStructure C)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) (X : C) :
    pivotalDimension ℂ p X = (fusionFPDim ℂ X : ℂ) := by
  rw [pivotalDimension_sum_simples,fusionFPDim_sum_simples,Complex.ofReal_sum]
  simp only [hp,Complex.ofReal_mul,Complex.ofReal_natCast]

namespace IsPseudoUnitary
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

variable (pu : IsPseudoUnitary C) (χ : GrothendieckRing C →+* ℂ)
include pu

theorem codegree_object : ∃ X : C, (fusionFPDim ℂ X : ℂ) = D / dualCodegree χ := by
  obtain ⟨p,hs,hp⟩ := pu.existsUnique_positivePivot.exists
  have nz : dualCodegree χ ≠ 0 := fun e => (dualCodegree_positive χ).ne' (congrArg Complex.re e)
  obtain ⟨X,h⟩ := dual_quotient_is_dimension p hs χ nz
  refine ⟨X,?_⟩
  simpa only [hp,p.fpDim_of_simples hp,fusionGlobalFPDim_eq_sum,Complex.ofReal_sum,
    Complex.ofReal_pow] using h.symm

theorem codegree_divides : IsIntegral ℤ (D / dualCodegree χ) := by
  obtain ⟨X,h⟩ := pu.codegree_object χ
  rw [← h,← fusionFPCharacter_of]
  exact grothendieck_character_isIntegral (Complex.ofRealHom.comp (fusionFPCharacter ℂ)) _

theorem codegree_dNumber (σ : ℂ ≃ₐ[ℚ] ℂ) :
    IsIntegral ℤ (dualCodegree χ / σ (dualCodegree χ)) := by
  obtain ⟨p,hs,-⟩ := pu.existsUnique_positivePivot.exists
  have h := spherical_dualCodegree_isDNumber p hs χ
  exact (isDNumber_iff_integral_ratios h.choose).mp h σ

end IsPseudoUnitary
end CatLib
