/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:36:54 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MarkedPassage
public import CatLib.FusionCategory.Grading.ChargedLift

/-! # A test for equivalence of extensions with a prescribed lift

The tensorator, central marking and twisted charge on the chosen
pieces record all the data needed to compare lifted realizations.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PicardMultiplication
open PicardMultiplication.CompatibleReassociation
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
    {D : Discrete G ⥤ BraidedAut k B} [D.Monoidal]

namespace PicardMultiplication.CoherentReassociation
variable {P : PicardMultiplication k G B} (a : P.CoherentReassociation)
    {b : P.NeutralCharge} (t : b.Twist D)
local notation "A" g:max => Functor.obj (BraidedAut.action D) (Discrete.mk g)

theorem passages_natural {m n : a.pieces} {g : G} (hm : m.degree = g) (hn : n.degree = g)
    (f : m ⟶ n) (X : B) :
    ChargeSquare (a.passages t (m := m) hm X) (a.passages t (m := n) hn X) f := by
  have e {w : a.pieces} (h : w.degree = g) :
      (supported t a.property.1 a.identityCorrection w h X).hom ≫
          (a.placement b ((A g).obj X)).hom ▷ w =
        w ◁ (a.placement b X).hom ≫ (a.passages t (m := w) h X).hom := by
    subst h
    exact a.placement_pass t w X
  unfold ChargeSquare
  apply (cancel_epi (m ◁ (a.placement b X).hom)).mp
  erw [whisker_exchange_assoc,← e hn,← reassoc_of% e hm,← whisker_exchange,
    ← reassoc_of% supported_natural t a.property.1 a.identityCorrection hm hn f X]
  rfl

end PicardMultiplication.CoherentReassociation

namespace FusionGrading.ChargedExtension
variable {X Y : ChargedExtension k G B} {x : X.charge.Twist D} {y : Y.charge.Twist D}
    {E F : LiftedExtension D}

/-- Component equivalence respecting the two charge identifications. -/
def EquivalentLift (x : X.charge.Twist D) (y : Y.charge.Twist D) : Prop :=
  ∃ j : X.fixed.2.products.ProductIso Y.fixed.2.products,
    j.Intertwines X.fixed.2.associator.val Y.fixed.2.associator.val ∧
      j.PreservesCharge X.charge Y.charge ∧ j.PreservesTwist x y

theorem RealizesLift.forget (h : X.RealizesLift x E) : X.Realizes E.extension := by
  obtain ⟨r,i,hi,w,_⟩ := h
  exact ⟨r,i,hi,w⟩

theorem RealizesLift.equivalent_iff [Finite G] (h : X.RealizesLift x E) (v : Y.RealizesLift y F) :
    E.IsEquivalent F ↔ EquivalentLift x y := by
  obtain ⟨r,i,hi,d,z⟩ := h
  obtain ⟨s,j,hj,c,u⟩ := v
  rw [r.liftedComparison_iff s d c z u]
  constructor
  · rintro ⟨p,l,hl,w,q⟩
    obtain ⟨m,hm,t,e,he⟩ := exists_productMap X.fixed.2.associator Y.fixed.2.associator
      p.equiv.functor p.degree
    let a : MarkedMap X.fixed.2.associator Y.fixed.2.associator :=
      { j := m, equiv := hm, w := t, e := (Functor.isoWhiskerLeft X.fixed.2.neutralFunctor e ≪≫ l).symm,
        monoidal := by
          exact inferInstanceAs (NatTrans.IsMonoidal
            (l.inv ≫ Functor.whiskerLeft X.fixed.2.neutralFunctor e.inv)) }
    have ca : PreservesHalfBraiding a.total a.e.symm X.half Y.half := w.congr e
    refine ⟨a.productIso,a.intertwines,(a.central_iff X.charge Y.charge).mp ca,
      (a.lift_iff x y ca).mp ?_⟩
    intro g m' hm' Z
    exact (q hm' Z).congr e (Y.fixed.2.associator.passages_natural y
      (((a.j.piecesComparison a.w).degree m').trans hm') ((p.degree m').trans hm')
        (e.hom.app m') Z)
  · rintro ⟨m,t,w,q⟩
    let e := m.markingIso t
    let : e.hom.IsMonoidal := m.markingIso_monoidal t
    exact ⟨m.toProductMap.piecesComparison t,e.symm,inferInstanceAs e.inv.IsMonoidal,
      (m.preservesCharge_iff X.charge Y.charge t).mp w,(m.preservesTwist_iff x y t w).mp q⟩

end FusionGrading.ChargedExtension
end CatLib
