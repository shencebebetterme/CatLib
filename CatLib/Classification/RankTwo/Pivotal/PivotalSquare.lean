/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.Classification.RankTwo.Pivotal.Radford
public import CatLib.TensorCategory.Sphericalization.SphericalCover

/-! # Normalization of a rank-two pivotal structure

On a simple object the pivotal component differs from the canonical
self-duality comparison by its Frobenius–Schur sign. Their fourth-dual
comparisons therefore agree, and simple decompositions extend this to all
objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo
open CatLib CategoryTheory CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every rank-two pivot is normalized by the canonical fourth-duality isomorphism. -/
theorem pivotal_square_eq_fourthDual (h : Fintype.card (SimpleClass C) = 2)
    (p : PivotalStructure C) (X : C) :
    p.iso.hom.app X ≫ (doubleDual C).map (p.iso.hom.app X) = (rankTwoFourthDual h).hom.app X := by
  let j := SphericalCover.fourthSquare p.iso
  have he (S : C) [Simple S] : j.hom.app S = (rankTwoFourthDual h).hom.app S := by
    let e := (object_selfDual ℂ h S).some
    obtain ⟨c, hc, ht⟩ := selfDualSimple_indicator_sign p S e
    have v := ht e.hom
    change p.iso.hom.app S ≫ (dualIso e).hom = c • e.hom at v
    have hp : p.iso.hom.app S = c • (FusionCenter.selfDualLift e).hom := by
      simpa [FusionCenter.selfDualLift, Linear.smul_comp] using v =≫ (dualIso e).inv
    have hv : (rankTwoFourthDual h).hom.app S =
        (rankTwoLift h S).1.hom ≫ (doubleDual C).map (rankTwoLift h S).1.hom := (rankTwoLift h S).2.symm
    rw [show j.hom.app S = _ from SphericalCover.fourthSquare_hom p.iso S, hp, sq_scale,
      hv, show (rankTwoLift h S).1.hom = _ from rankTwoSelfDualExtension_simple h S e]
    rcases hc with rfl | rfl <;> simp
  rw [← SphericalCover.fourthSquare_hom p.iso X]
  apply hom_ext_from_simple ℂ
  intro i f
  exact (j.hom.naturality f).trans ((congrArg (· ≫ _) (he i.rep)).trans ((rankTwoFourthDual h).hom.naturality f).symm)

end CatLib.RankTwo
