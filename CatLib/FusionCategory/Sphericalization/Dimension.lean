/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Fusion
public import CatLib.FusionCategory.Dimension.PositiveCharacter

/-! # Dimensions of the cover of a self-dual fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open CatLib.SphericalCover (fourthSquare coverAbelian signedSimpleEquiv signedRepIso uniform signScalar uniform_component)
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)

attribute [local instance] monoidal coverRigid abelian forgetMonoidal coverMonoidalPreadditive coverFusion

section
variable [Fintype (SimpleClass (Cover sd))]

/-- Doubling the number of simple labels doubles the Frobenius–Perron global
dimension because both lifts have the same underlying simple. -/
theorem globalFPDim_twice :
    fusionGlobalFPDim (C := Cover sd) ℂ = 2 * fusionGlobalFPDim (C := C) ℂ := by
  classical
  let F := SphericalCover.forget (fourthSquare (comparison sd))
  obtain ⟨hl,hc⟩ := forgetExact sd
  let j := comparison sd
  let : Abelian (SphericalCover (fourthSquare j)) := coverAbelian j
  have : (SphericalCover.forget (fourthSquare j)).PreservesMonomorphisms := inferInstanceAs F.PreservesMonomorphisms
  obtain ⟨χ,hχ⟩ := exists_positive_grothendieck_character (C := C)
  let ρ := ModularDimension.pullCharacter F χ
  have val (X : Cover sd) : ρ (GrothendieckRing.of X) = χ (GrothendieckRing.of X.obj) :=
    GrothendieckRing.lift_of ..
  let e : Bool × SimpleClass C ≃ SimpleClass (Cover sd) := signedSimpleEquiv j
  have row (b : Bool) (i : SimpleClass C) : ρ (GrothendieckRing.of (e (b,i)).rep) = χ (GrothendieckRing.of i.rep) := by
    exact (val _).trans (congrArg χ (GrothendieckRing.of_iso (F.mapIso (signedRepIso j b i))))
  have pos (i : SimpleClass (Cover sd)) : 0 < ρ (GrothendieckRing.of i.rep) := by
    obtain ⟨⟨b,k⟩,rfl⟩ := e.surjective i
    rw [row]
    exact hχ _
  rw [ModularDimension.globalFPDim_of_character ρ pos, ModularDimension.globalFPDim_of_character χ hχ,
    ← e.sum_comp, Fintype.sum_prod_type]
  simp [row, two_mul]

/-- The signed squares of the cover pivot recover twice the
sum of intrinsic squared norms downstairs. -/
theorem globalPivotalDimension_twice (p : PivotalStructure (Cover sd))
    (hp : ∀ A : Cover sd, pivotalDimension ℂ p A = quantumDimension ℂ A.lift.1.hom)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (∑ i : SimpleClass (Cover sd), pivotalDimension ℂ p i.rep ^ 2) = 2 * categoricalDimOfIso ℂ s := by
  classical
  let j := comparison sd
  let : Abelian (SphericalCover (fourthSquare j)) := coverAbelian j
  have : (SphericalCover.forget (fourthSquare j)).PreservesMonomorphisms := by
    let := (forgetExact sd).1
    exact inferInstanceAs (SphericalCover.forget (fourthSquare (comparison sd))).PreservesMonomorphisms
  let e : Bool × SimpleClass C ≃ SimpleClass (Cover sd) := signedSimpleEquiv j
  have row (b : Bool) (i : SimpleClass C) :
      pivotalDimension ℂ p (e (b,i)).rep ^ 2 = squaredNormOfIso ℂ (s i) := by
    have iso : pivotalDimension ℂ p (e (b,i)).rep = pivotalDimension ℂ p (uniform j b i.rep) :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover sd)).symm (pivotalDimension_iso p (signedRepIso j b i))
    let self := (sd i).some
    rw [iso, hp, uniform_component, FusionCenter.squaredNormOfIso_independent ℂ (s i) (selfDualLift self), squaredNorm_selfDualLift]
    change ((FusionCenter.quantumDimensionLinear ℂ i.rep) (signScalar b • j.hom.app i.rep))^2 = _
    rw [map_smul, show j.hom.app i.rep = _ from comparison_simple sd i.rep self]
    cases b <;> simp [signScalar,FusionCenter.quantumDimensionLinear]
  have base : categoricalDimOfIso ℂ s = ∑ i, squaredNormOfIso ℂ (s i) := by
    unfold categoricalDimOfIso
    congr 1
    ext i
    simp
  rw [base, ← e.sum_comp, Fintype.sum_prod_type]
  simp [row,two_mul]

end

include sd in
/-- The ENO dimension quotient descends through the actual spherical cover. -/
theorem dimension_quotient (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  have ht := spherical_global_dimension_quotient (coverPivotal sd) (coverPivotal_spherical sd)
  rw [globalPivotalDimension_twice sd (coverPivotal sd) (coverPivotal_dimension sd) s,
    globalFPDim_twice sd, Complex.ofReal_mul] at ht
  simpa only [Complex.ofReal_ofNat, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)] using ht

end CatLib.SelfDualSphericalization
