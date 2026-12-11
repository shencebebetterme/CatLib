module

public import CatLib.FusionCategory.Grading.ProductLifts

/-!
# The second cohomology torsor of systems of products

A product system determines a coherent braided action on the center. We
take its class up to monoidal intertwining of these actions. The resulting
classes carry the `H²(G, Inv(Z(B)))` action, implemented by twisting the
multiplication maps by monodromy and realizing them by new pairings.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Theorem 8.5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

/-- Transport an additive torsor along a bijection of its point set. -/
@[instance_reducible] def pullbackAddTorsor {A X Y : Type*} [AddGroup A] (e : X ≃ Y)
    (t : AddTorsor A Y) : AddTorsor A X := by
  letI := t
  exact {
    nonempty := e.nonempty_congr.mpr t.nonempty
    vadd := fun a x => e.symm (a +ᵥ e x)
    vsub := fun x y => e x -ᵥ e y
    zero_vadd := fun x => by
      change e.symm ((0 : A) +ᵥ e x) = x
      rw [zero_vadd, Equiv.symm_apply_apply]
    add_vadd := fun a b x => by
      change e.symm ((a + b) +ᵥ e x) = e.symm (a +ᵥ e (e.symm (b +ᵥ e x)))
      rw [add_vadd, Equiv.apply_symm_apply]
    vsub_vadd' := fun x y => by
      change e.symm ((e x -ᵥ e y) +ᵥ e y) = x
      rw [vsub_vadd, Equiv.symm_apply_apply]
    vadd_vsub' := fun a x => by
      change e (e.symm (a +ᵥ e x)) -ᵥ e x = a
      rw [Equiv.apply_symm_apply, vadd_vsub] }

namespace PicardMultiplication.AssociativeProducts
attribute [local instance] FusionCenter.actionCenterFusion
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B] (P : PicardMultiplication k G B)

/-- Identify two choices of products by a monoidal isomorphism of the
resulting actions, allowing all changes on the representative functors. -/
def isomorphism : Setoid P.AssociativeProducts := Setoid.ker liftClass

/-- Classes of associative products on the fixed pieces. -/
abbrev Classes := Quotient (isomorphism P)

/-- The bijection also applies when the obstruction is nonzero and both
sides are empty. -/
def liftEquiv : Classes P ≃ LiftClasses P.liftedClass_multiplicative.centerHom :=
  Setoid.quotientKerEquivOfSurjective _ (liftClass_surjective P)

variable {P} (m n : P.AssociativeProducts)

/-- The class of the actual family of binary multiplication functors. -/
def classOf : Classes P := Quotient.mk _ m

@[simp] theorem liftEquiv_classOf : liftEquiv P m.classOf = m.liftClass := rfl

/-- The criterion can be tested using only comparisons on `G`, with no
universe lifts and no separately imposed equation for the unit. -/
theorem classOf_eq_iff :
    m.classOf = n.classOf ↔ ∃ u : P.centerRepresentatives.Change P.centerRepresentatives,
      m.comparison.Multiplicative n.comparison u := by
  change Quotient.mk (isomorphism P) m = Quotient.mk _ n ↔ _
  rw [Quotient.eq]
  change Quotient.mk (Lift.isomorphism _) m.coherent.lift = Quotient.mk _ n.coherent.lift ↔ _
  rw [Quotient.eq]
  change m.coherent.lift.Isomorphic n.coherent.lift ↔ _
  rw [P.liftedRepresentatives.isomorphic_lift_iff]
  constructor
  · rintro ⟨u,h,_⟩
    exact ⟨{ iso := fun g => u.iso (.up g), monoidal := fun g => u.monoidal (.up g) },
      fun g l => h (.up g) (.up l)⟩
  · rintro ⟨u,h⟩
    let v : P.liftedRepresentatives.Change P.liftedRepresentatives :=
      { iso := fun g => u.iso g.down, monoidal := fun g => u.monoidal g.down }
    have w : m.coherent.val.Multiplicative n.coherent.val v := fun g l => h g.down l.down
    exact ⟨v,w,w.unit m.coherent.property n.coherent.property⟩

local notation "ρ" => P.liftedClass_multiplicative.centerHom
local notation "H²" => groupCohomology (twistedCoefficients (invertibleCoefficients (ρ))) 2

/-- Coordinates relative to a specified system `m`. -/
def classification : Classes P ≃ H² :=
  (liftEquiv P).trans (FusionCenter.liftClassification (C := B) m.coherent.lift)

@[simp] theorem classification_self : m.classification m.classOf = 0 :=
  BraidedAutEquivClass.Lift.invertibleClassification_self.{u+1,u}
    (FusionCenter.isMugerNondegenerate_center (C := B) k) m.coherent.lift

/-- Vanishing of the third obstruction makes the product classes a torsor.
The group acts through the monodromy of invertible central objects. -/
@[instance_reducible] def torsor (v : P.obstruction₃ = 0) : AddTorsor H² (Classes P) :=
  pullbackAddTorsor (liftEquiv P) (P.liftedClass_multiplicative.liftTorsor v)

variable (v : P.obstruction₃ = 0)
    (ξ : groupCohomology (twistedCoefficients (invertibleCoefficients
      P.liftedClass_multiplicative.centerHom)) 2)

/-- The torsor action is carried by `liftEquiv` to the action on lifts.
For a cocycle representative use `FusionCenter.liftTorsor_vadd_mk`. -/
theorem liftEquiv_vadd (x : Classes P) :
    letI := torsor v
    letI := P.liftedClass_multiplicative.liftTorsor v
    liftEquiv P (ξ +ᵥ x) = ξ +ᵥ liftEquiv P x :=
  (liftEquiv P).apply_symm_apply _

/-- Every cohomology translate is realized by new universal pairings
on the same pieces. -/
def twist : P.AssociativeProducts :=
  letI := P.liftedClass_multiplicative.liftTorsor v
  (liftClass_surjective P (ξ +ᵥ m.liftClass)).choose

theorem vadd_mk :
    letI := torsor v
    ξ +ᵥ m.classOf = (m.twist v ξ).classOf := by
  let _ := torsor v
  let _ := P.liftedClass_multiplicative.liftTorsor v
  apply (liftEquiv P).injective
  rw [liftEquiv_vadd v, liftEquiv_classOf, liftEquiv_classOf]
  exact (liftClass_surjective P (ξ +ᵥ m.liftClass)).choose_spec.symm

end PicardMultiplication.AssociativeProducts
end CatLib
