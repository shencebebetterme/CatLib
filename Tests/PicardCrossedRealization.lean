/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:54:14 +08:00
-/
import CatLib.FusionCategory.Grading.PicardCrossedRealization

/-! The fourth obstruction detects an actual crossed fusion realization.
Its neutral component has the prescribed braiding and its homogeneous products are the original balanced pairings. -/

open CategoryTheory CatLib CatLib.BraidedAutEquivClass CatLib.BraidedAutEquivClass.LiftClasses
open CatLib.PicardMultiplication.CoherentReassociation
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u

variable {k G : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {L : Type (u+1)} [Group L] {ρ : L →* BraidedAutEquivClass k C} (nd : IsMugerNondegenerate C)
    (ι : G →* L) (x : LiftClasses ρ)

example : sectorObstruction₄ nd ι x = 0 ↔
    ∃ (P : PicardMultiplication k G C) (_ : HasSectors nd ι x P)
      (a : P.Reassociation) (_ : P.CompatibleReassociation a) (s : G → G → G → kˣ)
      (R : (P.homogeneousGrading a).FusionRealization s),
      R.HasBraidedMarking C ∧ ∀ g h,
        Nonempty ((P.product g h).tensor.obj.toFunctor ⋙ ((P.presentation a).ι (g*h) ⋙ R.F) ≅
          (((P.presentation a).ι g ⋙ R.F).prod ((P.presentation a).ι h ⋙ R.F)) ⋙
            MonoidalCategory.tensor R.C) := by
  constructor
  · intro v
    obtain ⟨P,p⟩ := exists_sectors nd ι x
    obtain ⟨a,t⟩ := p.hasReassociation
    obtain ⟨s,R,r⟩ := (p.sectorObstruction₄_eq_zero_iff_marked t).mp v
    exact ⟨P,p,a,t,s,R,r,fun g h => ⟨(P.presentation a).productIso R g h⟩⟩
  · rintro ⟨P,p,a,t,s,R,r,_⟩
    exact (p.sectorObstruction₄_eq_zero_iff_crossed t).mpr ⟨s,R,r.crossed⟩

example (P : PicardMultiplication k G C) (p : HasSectors nd ι x P)
    (v : sectorObstruction₄ nd ι x = 0) (c d : P.CoherentReassociation) :
    ∃ (z : G → G → G → kˣ) (_ : IsNormalizedAssociator z) (_ : IsAssociatorCocycle z)
      (R : (P.homogeneousGrading c.val).FusionRealization z),
      R.HasBraidedMarking C ∧ ∃ J : P.BalancedTensorator, J.Intertwines (P.scale c.val z) d.val := by
  let := p.coherentTorsor v
  obtain ⟨z,hz,n,_,⟨R,r⟩,u⟩ := (p.marked_vadd_iff v c d (classOf d -ᵥ classOf c)).mp
    (vsub_vadd _ _)
  rw [twist_val] at u
  exact ⟨z,n,hz,R,r,u⟩
