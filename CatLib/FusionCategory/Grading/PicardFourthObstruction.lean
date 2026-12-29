/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:39:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardFourthPullback

/-! # Pentagon witnesses for the universal obstruction
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAut

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open BraidedAutEquivClass LiftClasses MonoidalSimplex
variable {G : Type u} [Group G] (nd : IsMugerNondegenerate C)
    (D : Discrete G ⥤ BraidedAut k C) [D.Monoidal]

local notation "H⁴" => groupCohomology (trivialAssociatorCoefficients G kˣ) 4

/-- A fourth obstruction is witnessed by actual products of the sectors
of the specified lift and actual balanced reassociations. With the
short-over-long sign the native pentagon defect is the inverse cocycle. -/
def IsFourthObstruction (x : H⁴) : Prop :=
  let e : G ≃* ULift.{u+1} G := MulEquiv.ulift.symm
  ∃ (P : PicardMultiplication k G C)
    (_ : HasSectors nd (e).toMonoidHom (liftClassAlong e (cls_classHom D)) P)
    (a : P.Reassociation) (_ : P.CompatibleReassociation a)
    (z : G → G → G → G → kˣ) (h : IsFourCocycle z),
      h.cohomologyClass = x ∧ (P.homogeneousGrading a).HasDefect z⁻¹

/-- The existential pentagon criterion agrees with the pullback,
independently of the sector representatives and the reassociations. -/
theorem isFourthObstruction_iff (x : H⁴) :
    IsFourthObstruction nd D x ↔ x = fourthPullback D (fourthKInvariant k C nd) := by
  let e : G ≃* ULift.{u+1} G := MulEquiv.ulift.symm
  rw [← short_sectorObstruction₄_eq_pullback e nd (cls_classHom D)]
  constructor
  · rintro ⟨P,p,a,h,z,c,rfl,w⟩
    have eq : h.defect = z⁻¹ := h.hasDefect.unique w
    have q : z = h.defect⁻¹ := (inv_inv z).symm.trans (congrArg Inv.inv eq.symm)
    subst z
    exact p.short_defect_class h
  · rintro rfl
    obtain ⟨P,p⟩ := exists_sectors nd (e).toMonoidHom (liftClassAlong e (cls_classHom D))
    obtain ⟨a,h⟩ := p.hasReassociation
    exact ⟨P,p,a,h,h.defect⁻¹,h.hasDefect.cocycle.inv,p.short_defect_class h,
      (inv_inv h.defect).symm ▸ h.hasDefect⟩

end CatLib.BraidedAut
