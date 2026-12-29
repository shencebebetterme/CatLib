/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:03:15 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedClasses
public import CatLib.FusionCategory.Grading.MarkedObstruction
public import CatLib.GroupTheory.PullbackTorsor

/-!
# Third cohomology acts simply transitively at a fixed categorical lift

A cocycle multiplies the associators of a homogeneous presentation and
keeps the marked charge and the lift comparison on its pieces. The result
is independent of the presentation and of the cocycle in its class, up to
actual crossed equivalence compatible with the marked lift.

This addresses the fixed-lift torsor in quantum-topology 4934c65, R1133,
copyright 2026 Anthropic PBC, Apache-2.0. The construction uses CatLib's
balanced products and their realized charges.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BimoduleFunctor CrossedBraiding
open Functor.Monoidal PicardModule FusionGrading PicardMultiplication
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {L D : Discrete G ⥤ BraidedAut k C} [L.Monoidal] [D.Monoidal]

namespace LiftedExtension
open PicardMultiplication.CoherentReassociation
variable [CharZero k] [Finite G] {nd : IsMugerNondegenerate C}
    {E F : LiftedExtension D}
local notation "H³" => groupCohomology (trivialAssociatorCoefficients G kˣ) 3

/-- On a charged presentation of the given extension, change each
associator by the corresponding value of a normalized cocycle. The new
realization must be crossed equivalent to the target over the lift. -/
def IsTwist (ξ : H³) (E F : LiftedExtension D) : Prop :=
  ∃ (z : G → G → G → kˣ) (hz : IsAssociatorCocycle z), IsNormalizedAssociator z ∧
    hz.cohomologyClass = ξ ∧
      ∃ (X : ChargedExtension k G C) (x : X.charge.Twist D), X.RealizesLift x E ∧
        ((X.fixed.2.associator.twist hz).realizeLift X.positive x).IsEquivalent F

namespace Presentation
variable (M : Presentation nd D)

/-- Transport the intrinsic torsor of associators to the classes of
crossed extensions via their realization equivalence. -/
@[instance_reducible] def torsor : AddTorsor H³ (LiftedExtension.Classes D) :=
  pullbackAddTorsor M.classification.symm M.base.fixed.2.associator.torsor

theorem classification_vadd (ξ : H³) (x : CoherentReassociation.Classes M.base.fixed.2.products) :
    letI := M.base.fixed.2.associator.torsor
    letI := M.torsor
    ξ +ᵥ M.classification x = M.classification (ξ +ᵥ x) := by
  let := M.base.fixed.2.associator.torsor
  exact congrArg (fun y => M.classification (ξ +ᵥ y)) (M.classification.symm_apply_apply x)

/-- The torsor formula on *any* presentation and *any* lift comparison.
The product equivalence need not be fixed beforehand. -/
theorem vadd_of_realizes {X : ChargedExtension k G C} {x : X.charge.Twist D}
    (h : X.RealizesLift x E) {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    letI := M.torsor
    hz.cohomologyClass +ᵥ E.classOf =
      ((X.fixed.2.associator.twist hz).realizeLift X.positive x).classOf := by
  let := M.torsor
  let := M.base.fixed.2.associator.torsor
  obtain ⟨y,w⟩ := M.classification.surjective E.classOf
  induction y using Quotient.inductionOn with
  | _ a =>
    have e : (a.realizeLift M.base.positive M.twist).IsEquivalent E :=
      LiftedExtension.classOf_eq_iff.mp w
    obtain ⟨j,d,p,q⟩ := ((a.realizesLift M.base.positive M.twist).equivalent_iff h).mp e
    have r : a = j.pullCoherent X.fixed.2.associator := Subtype.ext (j.pull_unique d)
    change M.classification a.classOf = _ at w
    rw [← w,M.classification_vadd,M.base.fixed.2.associator.vadd_mk,r,← j.pullCoherent_twist]
    exact liftClasses_pull M.base.positive X.positive M.twist x (X.fixed.2.associator.twist hz) j p q

/-- On the quotient by actual equivalences, translation is exactly
twisting by a normalized representative. -/
theorem vadd_iff (ξ : H³) (E F : LiftedExtension D) :
    letI := M.torsor
    ξ +ᵥ E.classOf = F.classOf ↔ IsTwist ξ E F := by
  let := M.torsor
  constructor
  · intro h
    obtain ⟨ω,hω,rfl⟩ := exists_associatorCocycle_of_class ξ
    obtain ⟨z,hz,n,q⟩ := hω.exists_normalized
    have c := (hω.cohomologyClass_eq_iff hz).mpr q
    obtain ⟨N,r⟩ := exists_of_lift nd E
    rw [c,M.vadd_of_realizes r hz] at h
    exact ⟨z,hz,n,c.symm,N.base,N.twist,r,LiftedExtension.classOf_eq_iff.mp h⟩
  · rintro ⟨z,hz,_,rfl,X,x,h,q⟩
    exact (M.vadd_of_realizes h hz).trans (LiftedExtension.classOf_eq_iff.mpr q)

end Presentation

/-- A nonempty fiber of the forgetful map to categorical actions is
a torsor for the third cohomology with trivial coefficients. -/
theorem exists_torsor (nd : IsMugerNondegenerate C) (h : Nonempty (LiftedExtension D)) :
    ∃ T : AddTorsor H³ (LiftedExtension.Classes D), ∀ (ξ : H³) (E F : LiftedExtension D),
      T.vadd ξ E.classOf = F.classOf ↔ IsTwist ξ E F := by
  obtain ⟨M,_⟩ := Presentation.exists_of_lift nd h.some
  exact ⟨M.torsor,M.vadd_iff⟩

/-- Twisting by cocycles characterizes the action even as a torsor
structure on the fixed quotient. -/
theorem existsUnique_torsor (nd : IsMugerNondegenerate C) (h : Nonempty (LiftedExtension D)) :
    ∃! T : AddTorsor H³ (LiftedExtension.Classes D), ∀ (ξ : H³) (E F : LiftedExtension D),
      T.vadd ξ E.classOf = F.classOf ↔ IsTwist ξ E F := by
  obtain ⟨T,t⟩ := exists_torsor nd h
  exact ⟨T,t,fun _ s => addTorsor_ext_of_quotient fun ξ E F =>
    (s ξ E F).trans (t ξ E F).symm⟩

end LiftedExtension

/-- The fixed-action torsor under the fourth obstruction criterion. -/
theorem BraidedAut.liftedExtension_torsor [CharZero k] [Finite G]
    {H : Type (u+1)} [Group H] (e : G ≃* H) (nd : IsMugerNondegenerate C)
    {σ : G →* BraidedAutEquivClass k C}
    (a : ∀ g, BraidedAut.cls (D.obj (Discrete.mk g)) = σ g)
    (h : BraidedAutEquivClass.LiftClasses.sectorObstruction₄ nd e.toMonoidHom
      (liftClassAlong e a) = 0) :
    ∃ T : AddTorsor (groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
      (LiftedExtension.Classes D),
      ∀ (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3) (E F : LiftedExtension D),
        T.vadd ξ E.classOf = F.classOf ↔ LiftedExtension.IsTwist ξ E F :=
  LiftedExtension.exists_torsor nd ((nonempty_liftedExtension_iff e nd a).mpr h)

end CatLib
