/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:38:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedModels
public import CatLib.FusionCategory.Grading.TrivializedProduct

/-!
# Lifting the associator quotient

For fixed products, a positive central charge and a twist, every
balanced tensorator of the identity preserves the specified lift.
Thus the actual realization is well-defined on classes. We also
record compatibility with arbitrary changes of the products.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory MonoidalOpposite FusionGrading
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
    {P Q : PicardMultiplication k G B} {s : P.NeutralCharge} {t : Q.NeutralCharge}
    {D : Discrete G ⥤ BraidedAut k B} [D.Monoidal]

theorem ProductIso.scalar_preservesCharge (q : G → G → kˣ) (s : P.NeutralCharge) :
    (scalar P q).PreservesCharge s s := by
  intro g X m
  change 𝟙 _ ≫ (s.iso g X m).hom = _ ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]
  rfl

theorem ProductIso.scalar_preservesTwist (q : G → G → kˣ) (x : s.Twist D) :
    (scalar P q).PreservesTwist x x := by
  intro g X m
  change 𝟙 _ ≫ ((x.charge g).iso X m).hom = _ ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]
  rfl

namespace CoherentReassociation
variable [IsAlgClosed k] [Finite G] (hs : s.Positive) (ht : t.Positive)
    (x : s.Twist D) (y : t.Twist D)
    (a : P.CoherentReassociation) (b : Q.CoherentReassociation)

/-- Mark the given products with the indicated charge and associator. -/
def charged : ChargedExtension k G B where
  fixed := ⟨P.classOf,P,rfl,a⟩
  charge := s
  positive := hs

variable [CharZero k]

/-- Actual lifted extension of the specified coherent products. -/
def realizeLift : LiftedExtension D :=
  ⟨(a.charged hs).realize,((a.charged hs).realizes.exists_liftComparison x).choose⟩

theorem realizesLift :
    (a.charged hs).RealizesLift x (a.realizeLift hs x) :=
  ((a.charged hs).realizes.exists_liftComparison x).choose_spec

theorem lifted_class_iff :
    (a.realizeLift hs x).classOf = (b.realizeLift ht y).classOf ↔
      ∃ j : P.ProductIso Q, j.Intertwines a.val b.val ∧ j.PreservesCharge s t ∧
        j.PreservesTwist x y :=
  LiftedExtension.classOf_eq_iff.trans ((a.realizesLift hs x).equivalent_iff (b.realizesLift ht y))

theorem lifted_congr (c : P.CoherentReassociation) (e : a.classOf = c.classOf) :
    (a.realizeLift hs x).classOf = (c.realizeLift hs x).classOf := by
  obtain ⟨q,h⟩ := (classOf_eq_iff c a).mp e.symm
  exact (a.lifted_class_iff hs hs x x c).mpr ⟨_,ProductIso.scalar_intertwines q c a h,
    ProductIso.scalar_preservesCharge _ _,ProductIso.scalar_preservesTwist _ _⟩

/-- The map to classes of extensions uses actual crossed equivalences
intertwining the lift isomorphisms. -/
def liftClasses : Classes P → LiftedExtension.Classes D :=
  Quotient.lift (fun a : P.CoherentReassociation => (a.realizeLift hs x).classOf)
    (fun a b h => a.lifted_congr hs x b (Quotient.sound h))

theorem liftClasses_mk :
    liftClasses hs x a.classOf = (a.realizeLift hs x).classOf := rfl

theorem liftClasses_pull (j : P.ProductIso Q) (p : j.PreservesCharge s t)
    (q : j.PreservesTwist x y) :
    liftClasses hs x (j.pullCoherent b).classOf = liftClasses ht y b.classOf :=
  ((j.pullCoherent b).lifted_class_iff hs ht x y b).mpr ⟨j,j.intertwines_pull b.val,p,q⟩

end CoherentReassociation
end CatLib.PicardMultiplication
