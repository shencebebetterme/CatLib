/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.TensorCategory.Sphericalization.SphericalCoverMonoidal
public import CatLib.Classification.RankTwo.Pivotal.Radford

/-! # Monoidal structure on the rank-two spherical cover -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.RankTwo.SphericalCover

open CatLib CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

open CatLib.SphericalCover

section RankTwo
variable {D : Type*} [Category* D] [FusionCategory ℂ D]
  [Fintype (SimpleClass D)] (h : Fintype.card (SimpleClass D) = 2)

/-- The actual category of normalized lifts in rank two. -/
abbrev Cover := SphericalCover (rankTwoFourthDual h)

/-- Rank two supplies all inputs to the monoidal sphericalization. -/
@[instance_reducible] def canonicalMonoidal : MonoidalCategory (Cover h) :=
  coverMonoidal (rankTwoFourthDual_monoidal h) (rankTwoLift h (𝟙_ D)) (Iso.ext (rankTwoLift_unit h))

end RankTwo

end CatLib.RankTwo.SphericalCover
