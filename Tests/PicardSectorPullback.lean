/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:12:41 +08:00
-/
import CatLib.FusionCategory.Grading.PicardSectorPullback
import CatLib.FusionCategory.Grading.PicardSectorTwist

/-! A coherent system over a group restricts to any subgroup. -/

open CategoryTheory CatLib CatLib.BraidedAutEquivClass CatLib.BraidedAutEquivClass.LiftClasses
universe u
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (u+1)} [Group G] {ρ : G →* BraidedAutEquivClass k C}
    {H : Type u} [Group H] {nd : IsMugerNondegenerate C} {ι : H →* G}
    {x : LiftClasses ρ} {P : PicardMultiplication k H C}

example (S : Subgroup H) (p : HasSectors nd ι x P) (c : P.CoherentReassociation) :
    Nonempty (P.comap S.subtype).CoherentReassociation := by
  apply (p.comap S.subtype).coherent_iff.mpr
  rw [sectorObstruction₄_comap, p.coherent_iff.mp ⟨c⟩, map_zero]
