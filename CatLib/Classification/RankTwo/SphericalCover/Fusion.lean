/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.Fusion
public import CatLib.Classification.RankTwo.SphericalCover.Pivotal
public import CatLib.FusionCategory.Center.Semisimplicity
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # The rank-two sphericalization is fusion -/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo.SphericalCover

open CatLib.SphericalCover

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

attribute [local instance] canonicalMonoidal coverRigid

@[instance_reducible] def canonicalAbelian : Abelian (Cover h) :=
  coverAbelian (rankTwoSelfDualExtension h)

attribute [local instance] canonicalAbelian

@[instance_reducible] def canonicalForgetMonoidal : (forget (rankTwoFourthDual h)).Monoidal :=
  forgetMonoidal (rankTwoFourthDual_monoidal h) (rankTwoLift h (𝟙_ C)) (Iso.ext (rankTwoLift_unit h))

attribute [local instance] canonicalForgetMonoidal

theorem coverMonoidalPreadditive : MonoidalPreadditive (Cover h) :=
  monoidalPreadditive_of_faithful (forget (rankTwoFourthDual h))

attribute [local instance] coverMonoidalPreadditive

/-- Extension problems in the signed cover split into the two signs. -/
theorem coverInjective (A : Cover h) : Injective A :=
  SelfDualSphericalization.coverInjective (rankTwoSelfDualSimples h) A

theorem forgetExact : PreservesFiniteLimits (forget (rankTwoFourthDual h)) ∧
    PreservesFiniteColimits (forget (rankTwoFourthDual h)) :=
  SelfDualSphericalization.forgetExact (rankTwoSelfDualSimples h)

theorem coverFusion : IsFusionCategory ℂ (Cover h) :=
  SelfDualSphericalization.coverFusion (rankTwoSelfDualSimples h)

/-- The signed cover with its canonical tensor product, duals, and fusion laws. -/
@[instance_reducible] def coverFusionCategory : FusionCategory ℂ (Cover h) := by
  letI := coverFusion h
  exact FusionCategory.ofExisting ℂ _

end CatLib.RankTwo.SphericalCover
