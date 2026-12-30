/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:45:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CurveInertia
public import CatLib.FusionCategory.Frobenius.PrimeToQuotient

/-! # Arithmetic groups with bounded ramification along curves

On the ordered cover all the inertia groups are subject to the same
power relation. We only impose these relations on images of inertia
of actual curves.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension

variable {R A : Type} [CommRing R] (P : NormalExtension R) (D : R) (r : ℕ)

def fullGroup : ProfiniteGrp.{0} := by
  have := quotient_disconnected (P.relations D) inferInstance
  exact ProfiniteGrp.of (P.Fundamental D)

def curvePowers : Subgroup (P.Fundamental D) :=
  (Subgroup.normalClosure ((fun b => P.project D (b^r)) '' P.curveInertia D)).topologicalClosure

instance : (P.curvePowers D r).Normal :=
  (Subgroup.normalClosure _).is_normal_topologicalClosure

instance : IsClosed (P.curvePowers D r : Set (P.Fundamental D)) := isClosed_closure

def boundedGroup : ProfiniteGrp.{0} := by
  have := quotient_disconnected (P.relations D) inferInstance
  have := quotient_disconnected (P.curvePowers D r) inferInstance
  exact ProfiniteGrp.of (P.Fundamental D ⧸ P.curvePowers D r)

def projection : P.Fundamental D →* P.boundedGroup D r := QuotientGroup.mk' _

theorem continuous_projection : Continuous (P.projection D r) := QuotientGroup.continuous_mk

theorem onto_projection : Function.Surjective (P.projection D r) := QuotientGroup.mk'_surjective _

theorem projected_orders :
    P.CurveOrders D ((P.projection D r).comp (P.project D)) r :=
  fun b hb => (QuotientGroup.eq_one_iff _).mpr
    ((Subgroup.normalClosure _).le_topologicalClosure (Subgroup.subset_normalClosure ⟨b,hb,rfl⟩))

variable {P D r} [Group A] [TopologicalSpace A] [T2Space A]

theorem CurveOrders.descend {f : P.Fundamental D →* A}
    (h : P.CurveOrders D (f.comp (P.project D)) r) (c : Continuous f) :
    ∃ g : P.boundedGroup D r →* A, Continuous g ∧ g.comp (P.projection D r) = f := by
  have sub : P.curvePowers D r ≤ f.ker := by
    apply Subgroup.topologicalClosure_minimal _ _ (isClosed_singleton.preimage c :
      IsClosed (f ⁻¹' {1}))
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨b,hb,rfl⟩
    exact h _ hb
  refine ⟨QuotientGroup.lift _ f sub,?_,MonoidHom.ext fun _ => rfl⟩
  have u := P.continuous_projection D r
  exact (u.isClosedMap.isQuotientMap u (P.onto_projection D r)).continuous_iff.mpr c

end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
