/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:11:11 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.RecouplingTangent
public import CatLib.FusionCategory.Rigidity.ThirdVanishing

/-!
# Infinitesimal rigidity in recoupling coordinates

A recoupling whose graded category admits duals is a fusion category. The
averaging theorem therefore applies to all such points, with no extra choice
of pivotal or spherical structure.
-/

@[expose] public section
namespace CatLib

open CategoryTheory
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- Conventional third cohomology vanishes for the existing compatible
structures underlying a split presentation of a fusion category. -/
theorem DavydovYetter.subsingleton_H3_of_existing (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsFusionCategory k C] : Subsingleton (DavydovYetter.H3 C k) := by
  let := FusionCategory.ofExisting k C
  exact DavydovYetter.subsingleton_H3 k C

namespace FusionMultiplicity.Rules.Recoupling

/-- Every dual-number pentagon above a rigid point is obtained by a normalized gauge. -/
theorem infinitesimallyRigid_of_rigid {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (A : N.Recoupling k) [RigidCategory A.Space] :
    A.InfinitesimallyRigid := by
  have := DavydovYetter.subsingleton_H3_of_existing (k := k) A.Space
  exact A.infinitesimallyRigid_of_subsingleton_H3

end FusionMultiplicity.Rules.Recoupling
end CatLib
