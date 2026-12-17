/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:55:51 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.BalancedFusion
public import CatLib.FusionCategory.Dimension.PositiveCharacter

/-! # Dimension descent for arbitrary complex fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open CatLib.SphericalCover (fourthSquare coverAbelian signedSimpleEquiv signedRepIso uniform signScalar uniform_component)
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

open scoped CatLib.BalancedCover.Cover
attribute [local instance] forgetMonoidal

section
variable [Fintype (SimpleClass (Cover C))]

/-- Doubling the number of simple labels doubles the Frobenius–Perron global
dimension because both lifts have the same underlying simple. -/
theorem globalFPDim_twice :
    fusionGlobalFPDim (C := Cover C) ℂ = 2 * fusionGlobalFPDim (C := C) ℂ := by
  classical
  let F := SphericalCover.forget (fourthSquare (comparison (C := C)))
  obtain ⟨hl,hc⟩ := forgetExact C
  let j := comparison (C := C)
  let : Abelian (SphericalCover (fourthSquare j)) := coverAbelian j
  have : (SphericalCover.forget (fourthSquare j)).PreservesMonomorphisms := inferInstanceAs F.PreservesMonomorphisms
  obtain ⟨χ,hχ⟩ := exists_positive_grothendieck_character (C := C)
  let ρ := ModularDimension.pullCharacter F χ
  have val (X : Cover C) : ρ (GrothendieckRing.of X) = χ (GrothendieckRing.of X.obj) :=
    GrothendieckRing.lift_of ..
  let e : Bool × SimpleClass C ≃ SimpleClass (Cover C) := signedSimpleEquiv j
  have row (b : Bool) (i : SimpleClass C) : ρ (GrothendieckRing.of (e (b,i)).rep) = χ (GrothendieckRing.of i.rep) := by
    exact (val _).trans (congrArg χ (GrothendieckRing.of_iso (F.mapIso (signedRepIso j b i))))
  have pos (i : SimpleClass (Cover C)) : 0 < ρ (GrothendieckRing.of i.rep) := by
    obtain ⟨⟨b,k⟩,rfl⟩ := e.surjective i
    rw [row]
    exact hχ _
  rw [ModularDimension.globalFPDim_of_character ρ pos, ModularDimension.globalFPDim_of_character χ hχ,
    ← e.sum_comp, Fintype.sum_prod_type]
  simp [row, two_mul]

/-- The signed squares of the cover pivot recover twice the
sum of intrinsic squared norms downstairs. -/
theorem globalPivotalDimension_twice (p : PivotalStructure (Cover C))
    (hp : ∀ A : Cover C, pivotalDimension ℂ p A = quantumDimension ℂ A.lift.1.hom)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (∑ i : SimpleClass (Cover C), pivotalDimension ℂ p i.rep ^ 2) = 2 * categoricalDimOfIso ℂ s := by
  classical
  let j := comparison (C := C)
  let : Abelian (SphericalCover (fourthSquare j)) := coverAbelian j
  have : (SphericalCover.forget (fourthSquare j)).PreservesMonomorphisms := by
    let := (forgetExact C).1
    exact inferInstanceAs (SphericalCover.forget (fourthSquare (comparison (C := C)))).PreservesMonomorphisms
  let e : Bool × SimpleClass C ≃ SimpleClass (Cover C) := signedSimpleEquiv j
  have row (b : Bool) (i : SimpleClass C) :
      pivotalDimension ℂ p (e (b,i)).rep ^ 2 = squaredNormOfIso ℂ (s i) := by
    have iso : pivotalDimension ℂ p (e (b,i)).rep = pivotalDimension ℂ p (uniform j b i.rep) :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover C)).symm (pivotalDimension_iso p (signedRepIso j b i))
    rw [iso, hp, uniform_component, FusionCenter.squaredNormOfIso_independent ℂ (s i) (j.app i.rep),
      squaredNorm_of_balanced ℂ (balanced_simple i.rep)]
    change ((FusionCenter.quantumDimensionLinear ℂ i.rep) (signScalar b • j.hom.app i.rep))^2 = _
    rw [map_smul]
    cases b <;> simp [signScalar, FusionCenter.quantumDimensionLinear, j]
  have base : categoricalDimOfIso ℂ s = ∑ i, squaredNormOfIso ℂ (s i) := by
    unfold categoricalDimOfIso
    congr 1
    ext i
    simp
  rw [base, ← e.sum_comp, Fintype.sum_prod_type]
  simp [row,two_mul]

end

/-- The ENO dimension quotient descends through the actual spherical cover. -/
theorem dimension_quotient (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  let : Finite (SimpleClass (Cover C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover C))
  have ht := spherical_global_dimension_quotient (coverPivotal C) (coverPivotal_spherical C)
  rw [globalPivotalDimension_twice C (coverPivotal C) (coverPivotal_dimension C) s,
    globalFPDim_twice C, Complex.ofReal_mul] at ht
  simpa only [Complex.ofReal_ofNat, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)] using ht

end CatLib.BalancedCover

-- Historical declaration names used by the paper readers.
namespace CatLib.RankFour.DualPairCover
export CatLib.BalancedCover (globalFPDim_twice globalPivotalDimension_twice dimension_quotient)
end CatLib.RankFour.DualPairCover
