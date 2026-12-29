/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:57:33 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwistLiftComparison

public import CatLib.GroupTheory.ScalarCohomologyEquiv

/-! # Twisting a prescribed categorical lift commutes with relabelling

Compare the two homogeneous realizations over the relabelled extension.
The comparison still respects the two markings after twisting, and the
lifted comparison theorem then identifies the actual crossed extensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.LiftedExtension
open CategoryTheory MonoidalCategory FusionGrading
open PicardMultiplication.CoherentReassociation
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Group H] [Finite G] [Finite H]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (e : H ≃* G)
local notation "R" => Discrete.monoidalFunctor e.toMonoidHom ⋙ D

/-- A pair of realizations of the same lift remains equivalent over the
lift when both reassociations are twisted by corresponding cocycles. -/
theorem reindex_twisted_realizations
    {E : LiftedExtension D} {X : ChargedExtension k G C} {x : X.charge.Twist D}
    {Y : ChargedExtension k H C} {y : Y.charge.Twist (R)}
    (r : X.RealizesLift x E) (s : Y.RealizesLift y (E.reindex e))
    {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) (n : IsNormalizedAssociator z) :
    ((Y.fixed.2.associator.twist (hz.comap e.toMonoidHom)).realizeLift Y.positive y).IsEquivalent
      (((X.fixed.2.associator.twist hz).realizeLift X.positive x).reindex e) := by
  obtain ⟨f,i,hi,hf,lf⟩ := r
  obtain ⟨g,j,hj,hg,lg⟩ := s
  obtain ⟨f',i',hi',hf',lf'⟩ := f.exists_reindex (X := E) e hf lf
  obtain ⟨p,t,ht,w,l⟩ := (g.liftedComparison_iff f' hg hf' lg lf').mp
    (IsEquivalent.refl (E.reindex e))
  let a := Y.fixed.2.associator
  let b := X.fixed.2.associator
  let a' := a.twist (hz.comap e.toMonoidHom)
  let b' := b.twist hz
  obtain ⟨u,v,hv,hu,lu⟩ := a'.realizesLift Y.positive y
  obtain ⟨m,o,ho,hm,lm⟩ := b'.realizesLift X.positive x
  obtain ⟨m',o',ho',hm',lm'⟩ := m.exists_reindex (X := b'.realizeLift X.positive x) e hm lm
  apply (u.liftedComparison_iff m' hu hm' lu lm').mpr
  exact ⟨twistComparison e p hz,twistIso e p hz t,twistIso_monoidal e p hz n t,
    twistIso_half e p hz n t w,twistIso_lift e p hz n t l⟩

variable (nd : IsMugerNondegenerate C) (E F : LiftedExtension D)
local notation "H³" => groupCohomology (trivialAssociatorCoefficients G kˣ) 3

include nd in
theorem IsTwist.reindex {E F : LiftedExtension D} {ξ : H³} (h : IsTwist ξ E F) :
    IsTwist (scalarPullbackEquiv kˣ e 3 ξ) (E.reindex e) (F.reindex e) := by
  obtain ⟨z,hz,n,rfl,X,x,r,v⟩ := h
  obtain ⟨M,s⟩ := Presentation.exists_of_lift nd (E.reindex e)
  refine ⟨_,hz.comap e.toMonoidHom,n.comap e.toMonoidHom,(hz.pullbackEquiv_class e).symm,
    M.base,M.twist,s,?_⟩
  let U := (X.fixed.2.associator.twist hz).realizeLift X.positive x
  exact (reindex_twisted_realizations e r s hz n).trans ((U.isEquivalent_reindex_iff F e).mpr v)

include nd in
/-- Relabelling along a group isomorphism preserves and reflects twists.
The degree-three cohomology labels transform by pullback. -/
theorem isTwist_reindex_iff (e : H ≃* G) (ξ : H³) :
    IsTwist (scalarPullbackEquiv kˣ e 3 ξ) (E.reindex e) (F.reindex e) ↔ IsTwist ξ E F := by
  refine ⟨fun h => ?_,fun h => h.reindex e nd⟩
  obtain ⟨η,hη,_⟩ := E.existsUnique_twist nd F
  have t := (E.reindex e).existsUnique_twist nd (F.reindex e)
  have d := (scalarPullbackEquiv kˣ e 3).injective (t.unique h (hη.reindex e nd))
  exact d.symm ▸ hη

end CatLib.LiftedExtension
