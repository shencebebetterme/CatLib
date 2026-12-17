/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.SphericalCover.Spherical
public import CatLib.FusionCategory.Sphericalization.Dimension
public import CatLib.Classification.RankTwo.SphericalCover.DimensionQuotient

/-! # Dimension descent through the spherical cover

The two lifts of a simple have equal Frobenius–Perron dimensions and opposite
pivotal dimensions. Both global dimensions therefore double. ENO divisibility
on the spherical cover gives divisibility for the original category.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.RankTwo.SphericalCover

open CatLib.SphericalCover
open CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (h : Fintype.card (SimpleClass C) = 2)

attribute [local instance] canonicalAbelian canonicalMonoidal coverRigid canonicalForgetMonoidal
  coverMonoidalPreadditive coverFusion coverFusionCategory

section

variable [Fintype (SimpleClass (Cover h))]

/-- Doubling the number of simple labels doubles the Frobenius–Perron global
dimension because both lifts have the same underlying simple. -/
theorem globalFPDim_twice :
    fusionGlobalFPDim (C := Cover h) ℂ = 2 * fusionGlobalFPDim (C := C) ℂ :=
  SelfDualSphericalization.globalFPDim_twice (rankTwoSelfDualSimples h)

/-- In rank two the signed squares of the cover pivot recover twice the
sum of intrinsic squared norms downstairs. -/
theorem globalPivotalDimension_twice (p : PivotalStructure (Cover h))
    (hp : ∀ A : Cover h, pivotalDimension ℂ p A = quantumDimension ℂ A.lift.1.hom)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (∑ i : SimpleClass (Cover h), pivotalDimension ℂ p i.rep ^ 2) = 2 * categoricalDimOfIso ℂ s :=
  SelfDualSphericalization.globalPivotalDimension_twice (rankTwoSelfDualSimples h) p hp s

/-- Algebraic integrality of the intrinsic dimension quotient descends from
the actual spherical cover. -/
theorem dimension_quotient_descends (p : PivotalStructure (Cover h)) (hs : p.IsSpherical)
    (hp : ∀ A : Cover h, pivotalDimension ℂ p A = quantumDimension ℂ A.lift.1.hom)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  obtain ⟨hl,hc⟩ := forgetExact h
  have ht := spherical_cover_dimension_quotient (forget (rankTwoFourthDual h)) h p hs
  rw [globalPivotalDimension_twice h p hp s, globalFPDim_twice h, Complex.ofReal_mul] at ht
  simpa only [Complex.ofReal_ofNat, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)] using ht

end

include h

/-- In every complex fusion category of rank two, the ratio of the intrinsic
global dimension to the Frobenius–Perron dimension is an algebraic integer. -/
theorem rankTwo_dimension_quotient (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  let : Finite (SimpleClass (Cover h)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover h))
  exact dimension_quotient_descends h (coverPivotal h) (coverPivotal_spherical h) (coverPivotal_dimension h) s

/-- Every complex fusion category of rank two admits a spherical structure. -/
theorem rankTwo_admits_spherical : AdmitsSphericalStructure C := by
  let s (i : SimpleClass C) := (rankTwoSelfDualExtension h).app i.rep
  exact spherical_of_category_dimension_ratio h s (rankTwo_dimension_quotient h s)

end CatLib.RankTwo.SphericalCover
