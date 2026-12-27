/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:12:15 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardPullback
public import CatLib.FusionCategory.Grading.PicardSectorObstruction

/-! # Naturality of the fourth obstruction of a braided action

Restrict the action along a homomorphism of groups. Its sector products
give a normalized multiplication for the restricted action. The fourth
obstruction pulls back by the induced map in group cohomology.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass.LiftClasses
open CategoryTheory MonoidalCategory PicardModule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (u+1)} [Group G] {ρ : G →* BraidedAutEquivClass k C}
    {H K : Type u} [Group H] [Group K] {nd : IsMugerNondegenerate C} {ι : H →* G}
    {x : LiftClasses ρ} (f : K →* H)

/-- Restriction preserves the realization of a fixed lift by sector products. -/
theorem HasSectors.comap {P : PicardMultiplication k H C} (p : HasSectors nd ι x P) :
    HasSectors nd (ι.comp f) x (P.comap f) := by
  let := PicardModule.monoidal k C nd
  obtain ⟨F,m,h,a,J,q⟩ := p
  have w {a b c : H} (e : a*b = c) :
      (P.productTo e).IsProductMap
        (sectorTensorTo.{u,u+1} nd F ((congrArg ι e.symm).trans (map_mul ι a b)))
        (J a) (J b) (J c) := by
    subst c
    exact q a b
  exact ⟨F,m,h,a,fun i => J (f i),fun i j => w (map_mul f i j).symm⟩

variable (nd ι x)

/-- The class associated with a lift is natural for any further change
of the grading group, including restriction to a subgroup. -/
theorem sectorObstruction₄_comap :
    sectorObstruction₄ nd (ι.comp f) x = scalarPullback kˣ f 4 (sectorObstruction₄ nd ι x) := by
  let p := (exists_sectors nd ι x).choose_spec
  exact ((exists_sectors nd (ι.comp f) x).choose_spec.obstruction₄_congr (p.comap f)).trans
    (PicardMultiplication.obstruction₄_comap f p.hasReassociation (p.comap f).hasReassociation)

end CatLib.BraidedAutEquivClass.LiftClasses
