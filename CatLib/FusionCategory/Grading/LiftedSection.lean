/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:39:47 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardComponentAction
public import CatLib.FusionCategory.Grading.PicardTwistProduct

/-!
# The prescribed action on recovered components

A positive charge converts the pieces to left Picard modules. Pulling
the negative section back along an identification of the action
determines a specific twisted charge on the original pieces. The product
equation follows by specializing the central product to that section.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.NeutralCharge.Positive
open CategoryTheory MonoidalCategory MonoidalOpposite PicardModule FusionCenter
open Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C} {b : P.NeutralCharge} (hb : b.Positive)
    (nd : IsMugerNondegenerate C) {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
local notation "S₀" a:max => picard b hb a
local notation "M" a:max => FiniteSemisimpleBimoduleCategory.carrier (P.piece a)
local notation "A₀" g:max => Functor.obj (BraidedAut.action D) (Discrete.mk g)
local notation "R" => reverseBraided (A := C)
local notation "E" => CategoryTheory.Equivalence.functor (boundaryEquivalence k C nd)

/-- Choose the section used by the central comparison of all products. -/
def negativeSection : BraidedAut.SectionIso (transportFunctor.{u,u+1} k C) R E := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  exact (coherentTransport_negative.{u,u+1} nd).choose

variable (i : D ≅ hb.action ⋙ (boundaryEquivalence k C nd).functor)

def sectionAt (g : G) :=
  (negativeSection nd).onAction (F := hb.action) (D := D) i (Discrete.mk g)

instance sectionAt_monoidal (g : G) : (hb.sectionAt nd i g).hom.IsMonoidal := by
  unfold sectionAt
  infer_instance

theorem comparison_eq (g : G) (Z : Center C) (m : M g) :
    ((hb.comparison g).iso Z m).hom = ((S₀ g).translation.iso Z m).hom ≫
      (b.iso g ((S₀ g).centralTransport.obj Z).1 m).hom := by
  have h := (S₀ g).translation.pull_preservedBy (hb.equivalence g).functor
    (hb.equivalence g).toEquivalence.fullyFaithfulFunctor Z m
  exact (Category.id_comp _).symm.trans h

def sectionCharge (g : G) : TwistedCharge (A₀ g) (M g) :=
  twistedCharge.{u,u+1} (S₀ g) (hb.sectionAt nd i g)

omit [D.Monoidal] in
theorem sectionCharge_eq (g : G) (X : C) (m : M g) :
    ((hb.sectionCharge nd i g).iso X m).inv ≫ (b.iso g X m).hom =
      ((hb.comparison g).iso ((R).obj ((A₀ g).obj X)) m).hom ≫
        m ⊴ᵣ ((hb.sectionAt nd i g).hom.app X).f := by
  let f := ((hb.sectionAt nd i g).hom.app X).f
  let Z := (R).obj ((A₀ g).obj X)
  change (((S₀ g).translation.iso Z m).hom ≫ f ⊵ₗ m) ≫ _ = _
  rw [hb.comparison_eq,Category.assoc,Category.assoc]
  exact congrArg (((S₀ g).translation.iso Z m).hom ≫ ·) (b.charge g f m)

variable {a : P.Reassociation} (ha : P.CompatibleReassociation a)

/-- Compatibility of the action identification with the recovered products. -/
def CompatibleAction : Prop :=
  letI := monoidal k C nd
  letI := boundaryMonoidal k C nd
  letI := hb.actionMonoidal nd ha
  i.hom.IsMonoidal

/-- The section provides a twisted charge with the specified tensorator. -/
def sectionTwist (q : hb.CompatibleAction nd i ha) : b.Twist D where
  charge := hb.sectionCharge nd i
  product g h X m n := by
    let := monoidal k C nd
    let := boundaryMonoidal k C nd
    let := hb.actionMonoidal nd ha
    let : i.hom.IsMonoidal := q
    have w := (negativeSection nd).onAction_mul i
      (S := coherentTransport.{u,u+1} nd) (coherentTransport_negative.{u,u+1} nd).choose_spec
      (Discrete.mk g) (Discrete.mk h) X
    have r := (hb.realizes g h nd).section_product
      ((R).map ((BraidedAut.actionMul D (Discrete.mk g) (Discrete.mk h)).hom.app X))
      ((hb.sectionAt nd i g).hom.app ((A₀ h).obj X))
      ((hb.sectionAt nd i h).hom.app X) ((hb.sectionAt nd i (g*h)).hom.app X)
      w m n
    dsimp only
    rw [← Category.assoc _ _ ((P.product g h).outer.rightIso m n X).hom,
      ← Category.assoc _ _ ((P.product g h).outer.rightIso m n X).hom,
      hb.sectionCharge_eq,hb.sectionCharge_eq,hb.sectionCharge_eq,
      Category.assoc,Category.assoc]
    exact r

end CatLib.PicardMultiplication.NeutralCharge.Positive
