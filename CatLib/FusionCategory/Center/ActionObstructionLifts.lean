/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:24:19 +08:00
-/
module

public import CatLib.FusionCategory.Center.ActionObstructionCenter
public import CatLib.TensorCategory.Extension.LiftTorsor

/-! # Classifying categorical lifts by invertible objects

For a nondegenerate braided fusion category `B`, the isomorphism classes
of all lifts of `ρ : G → Autᵇʳ(B)` form a torsor for `H²(G, Inv(B))` when
`O₃(ρ) = 0`. This includes actions with different representative functors.
The group acts by the actual monodromy twists of multiplication isomorphisms.
In particular, for a fusion category `C` we obtain the classification with
coefficients in `Inv(Z(C))` without a choice of braiding on `C`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorIdentityAut BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {G : Type (max u v)} [Group G]

namespace BraidedAutEquivClass.Lift
attribute [local instance] Abelian.hasFiniteBiproducts
variable {B : Type (max u v)} [Category.{v} B] [BraidedFusionCategory k B]
  {ρ : G →* BraidedAutEquivClass k B} (nd : IsMugerNondegenerate B) (L : Lift ρ)

/-- The classes of all lifts, with `L` as origin, in invertible-object coordinates. -/
def invertibleClassification : LiftClasses ρ ≃
    groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2 :=
  L.classification.trans (invertibleCohomology ρ nd 2).toEquiv

@[simp] theorem invertibleClassification_self :
    L.invertibleClassification nd (Quotient.mk (isomorphism ρ) L) = 0 := by
  change invertibleCohomology ρ nd 2 (L.classification _) = 0
  rw [classification_self, map_zero]

/-- Translation structure on all categorical actions representing `ρ`. -/
@[instance_reducible] def invertibleTorsor :
    AddTorsor (groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2)
      (LiftClasses ρ) :=
  CoefficientTransport.torsor (invertibleCohomology ρ nd 2) L.torsor

variable {j : G → G → (Skeleton B)ˣ}

/-- Postcompose the multiplication maps of the given action by the
monodromy automorphisms of `j(a,b)`, leaving the functors unchanged. -/
def invertibleTwist (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) : Lift ρ :=
  L.twist (CoefficientTransport.two _ (monodromy_equivariant ρ nd) hj)

/-- Evaluate the monodromy-twisted multiplication at an object of `B`. -/
theorem invertibleTwist_comparison (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j)
    (a b : G) (X : B) :
    ((L.invertibleTwist nd hj).comparisons.iso a b).hom.app X =
      (L.comparisons.iso a b).hom.app X ≫
        (monodromyEquiv k nd (j a b)).app ((L.representatives.F (a*b)).obj X) :=
  L.twist_comparison (CoefficientTransport.two _ (monodromy_equivariant ρ nd) hj) a b X

/-- Every class `[j]` is realized by the corresponding twist of the original lift. -/
theorem invertibleClassification_twist (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) :
    L.invertibleClassification nd (Quotient.mk (isomorphism ρ) (L.invertibleTwist nd hj)) =
      hj.cohomologyClass := by
  change invertibleCohomology ρ nd 2 (L.classification _) = _
  rw [invertibleTwist, classification_twist, invertibleCohomology, CoefficientTransport.cohomology_two]
  apply (IsTwistedTwoCocycle.cohomologyClass_eq_iff _ _).mpr
  exact ⟨fun _ => 1, fun a b => by simp⟩

/-- Taking a difference of isomorphism classes gives their relative coordinate. -/
theorem invertible_vsub_mk (M N : Lift ρ) :
    letI := L.invertibleTorsor nd
    Quotient.mk (isomorphism ρ) M -ᵥ Quotient.mk (isomorphism ρ) N =
      N.invertibleClassification nd (Quotient.mk (isomorphism ρ) M) := rfl

/-- Torsor translation is the monodromy twist on actual group actions. -/
theorem invertible_vadd_mk (M : Lift ρ)
    (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) :
    letI := L.invertibleTorsor nd
    hj.cohomologyClass +ᵥ Quotient.mk (isomorphism ρ) M =
      Quotient.mk (isomorphism ρ) (M.invertibleTwist nd hj) :=
  (M.invertibleClassification nd).symm_apply_eq.mpr (M.invertibleClassification_twist nd hj).symm

/-- Vanishing of the obstruction suffices for the classification, without a
previously chosen system of representatives or an origin. -/
theorem invertibleClassification_of_vanishing (h : invertibleObstruction₃ ρ nd = 0) :
    Nonempty (LiftClasses ρ ≃ groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2) :=
  ((invertibleObstruction₃_eq_zero_iff_lift ρ nd).mp h).map (invertibleClassification nd)

end BraidedAutEquivClass.Lift

namespace FusionCenter
variable {C : Type u} [Category.{v} C] [FusionCategory k C]
attribute [local instance] actionCenterFusion

variable {ρ : G →* BraidedAutEquivClass k (Center C)}

/-- A lift as origin identifies the isomorphism classes of all braided
categorical actions inducing `ρ` with `H²(G, Inv(Z(C)))`. -/
def liftClassification (L : Lift ρ) :
    LiftClasses ρ ≃ groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2 :=
  L.invertibleClassification (isMugerNondegenerate_center k)

/-- The full classification after vanishing, with no fixed representative functors. -/
theorem liftClassification_of_vanishing (h : obstruction₃ ρ = 0) :
    Nonempty (LiftClasses ρ ≃ groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2) :=
  Lift.invertibleClassification_of_vanishing (isMugerNondegenerate_center k) h

/-- The intrinsic second-cohomology torsor of lifts to actions on the center. -/
@[instance_reducible] def liftTorsor (h : obstruction₃ ρ = 0) :
    AddTorsor (groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2)
      (LiftClasses ρ) :=
  (Classical.choice ((obstruction₃_eq_zero_iff_lift ρ).mp h)).invertibleTorsor
    (isMugerNondegenerate_center k)

/-- The action on the center obtained from `L` by a two-cocycle of
invertible central objects, using the canonical braiding of the center. -/
def twistLift (L : Lift ρ) {j : G → G → (Skeleton (Center C))ˣ}
    (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) : Lift ρ :=
  L.invertibleTwist (isMugerNondegenerate_center k) hj

/-- Every categorical action is translated by the monodromy twist of its
original multiplication maps. -/
theorem liftTorsor_vadd_mk (h : obstruction₃ ρ = 0) (L : Lift ρ)
    {j : G → G → (Skeleton (Center C))ˣ} (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) :
    letI := liftTorsor h
    hj.cohomologyClass +ᵥ Quotient.mk (Lift.isomorphism ρ) L =
      Quotient.mk (Lift.isomorphism ρ) (twistLift L hj) :=
  L.invertible_vadd_mk (isMugerNondegenerate_center k) L hj

end FusionCenter
end CatLib
