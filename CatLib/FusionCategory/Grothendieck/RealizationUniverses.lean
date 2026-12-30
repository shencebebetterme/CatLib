/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:23:46 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationResize
public import CatLib.FusionCategory.Grothendieck.MarkedClasses
public import CatLib.FusionCategory.Grothendieck.RealizationChoices
public import CatLib.Classification.RuleClasses
public import CatLib.TensorCategory.Functor.Equivalence.Properties
public import CatLib.TensorCategory.RankFiniteness.Transport

/-! # Changing universes for a fixed fusion table

All four comparisons are induced by one change of marked model. The
forgetful maps commute with these comparisons on representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v u' v' w

section Lift

variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {a d} {h : t.Laws a d}

namespace BraidedRealization

/-- Pull back the braiding along the marked change of model. -/
def resize (P : BraidedRealization k h) : BraidedRealization.{max u w,max v w,w} k h := by
  let e := (Realization.resize_labels.{u,v} P.toRealization).choose
  let : e.functor.Monoidal :=
    (Realization.resize_labels.{u,v} P.toRealization).choose_spec.2.1.some
  exact (Realization.resize.{u,v} P.toRealization).withBraiding
    (BraidedCategory.ofFullyFaithful e.functor)

def resizeEquivalence (P : BraidedRealization k h) :
    LinearBraidedEquivalence k (resize.{u,v} P).C P.C := by
  let e := (Realization.resize_labels.{u,v} P.toRealization).choose
  let : e.functor.Monoidal :=
    (Realization.resize_labels.{u,v} P.toRealization).choose_spec.2.1.some
  exact {
    equiv := e
    braided := braidedOfFullyFaithful e.functor
    additive := Functor.additive_of_preserves_binary_products _
    linear := (Realization.resize_labels.{u,v} P.toRealization).choose_spec.1 }

variable (P : BraidedRealization k h)

theorem resize_labels (i : Fin n) :
    SimpleClass.equivOfEquivalence (resizeEquivalence.{u,v} P).equiv
      ((resize.{u,v} P).labels i) = P.labels i :=
  (Realization.resize_labels.{u,v} P.toRealization).choose_spec.2.2 i

theorem exists_resize :
    ∃ (Q : BraidedRealization.{max u w,max v w,w} k h) (E : LinearBraidedEquivalence k Q.C P.C),
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i := by
  exact ⟨resize.{u,v} P,resizeEquivalence.{u,v} P,resize_labels.{u,v} P⟩

end BraidedRealization

namespace RibbonRealization

def resize (P : RibbonRealization k h) : RibbonRealization.{max u w,max v w,w} k h :=
  ⟨BraidedRealization.resize.{u,v} P.toBraidedRealization,
    P.ribbon.pullback (BraidedRealization.resizeEquivalence.{u,v} P.toBraidedRealization).equiv.functor⟩

theorem resize_equivalent (P : RibbonRealization k h) :
    (resize.{u,v} P).ribbon.EquivalentOver k P.ribbon :=
  ⟨BraidedRealization.resizeEquivalence.{u,v} P.toBraidedRealization, P.ribbon.map_pullback _⟩

variable (P : RibbonRealization k h)

theorem resize_twist (X : (resize.{u,v} P).C) :
    let E := BraidedRealization.resizeEquivalence.{u,v} P.toBraidedRealization
    E.equiv.functor.map ((resize.{u,v} P).ribbon.θ.hom.app X) =
      P.ribbon.θ.hom.app (E.equiv.functor.obj X) :=
  P.ribbon.map_pullback _ X

end RibbonRealization

end Lift

variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {a d} {h : t.Laws a d}

namespace Realization

theorem resize_basedEquivalent (P : Realization k h) :
    (resize.{u,v} P).identification.BasedEquivalent P.identification := by
  obtain ⟨e,l,m,labels⟩ := resize_labels.{u,v} P
  refine ⟨e,l,m,fun i => ?_⟩
  change Nonempty (e.functor.obj ((resize.{u,v} P).labels i).rep ≅ (P.labels i).rep)
  rw [← labels i]
  exact ⟨(SimpleClass.mapRepIso e.functor _).symm⟩

variable (k h)

/-- Numbered realizations, retaining the marking. -/
def markedClassesResize :
    Quotient (markedSetoid.{max u w,max v w,w} k h) ≃ Quotient (markedSetoid.{max u' w,max v' w,w} k h) := by
  refine quotientEquivOfCover _ _ resize.{u',v'} ?_ ?_
  · intro P Q
    rw [markedSetoid_iff,markedSetoid_iff]
    have p := resize_basedEquivalent.{u',v'} P
    have q := resize_basedEquivalent.{u',v'} Q
    exact ⟨fun e => p.trans (e.trans q.symm),fun e => p.symm.trans (e.trans q)⟩
  · intro P
    exact ⟨resize.{u,v} P,
      (resize_basedEquivalent.{u',v'} _).trans (resize_basedEquivalent.{u,v} P)⟩

/-- Tensor equivalence classes, forgetting the marking. -/
def tensorClassesResize :
    Quotient (tensorSetoid.{max u w,max v w,w} k h) ≃ Quotient (tensorSetoid.{max u' w,max v' w,w} k h) := by
  refine quotientEquivOfCover _ _ resize.{u',v'} ?_ ?_
  · intro P Q
    rw [tensorSetoid_iff,tensorSetoid_iff]
    have p := resize_equivalent.{u',v'} P
    have q := resize_equivalent.{u',v'} Q
    exact ⟨fun e => p.trans (e.trans q.symm),fun e => p.symm.trans (e.trans q)⟩
  · intro P
    exact ⟨resize.{u,v} P,(tensorSetoid_iff _ _).mpr
      ((resize_equivalent.{u',v'} _).trans (resize_equivalent.{u,v} P))⟩

theorem tensorClassesResize_forgetMarking (x : Quotient (markedSetoid.{max u w,max v w,w} k h)) :
    tensorClassesResize.{u,v,u',v'} k h (forgetMarking k h x) =
      forgetMarking k h (markedClassesResize.{u,v,u',v'} k h x) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

end Realization

namespace BraidedRealization

variable (k h)

def braidedClassesResize :
    Quotient (braidedSetoid.{max u w,max v w,w} k h) ≃ Quotient (braidedSetoid.{max u' w,max v' w,w} k h) := by
  refine quotientEquivOfCover _ _ resize.{u',v'} ?_ ?_
  · intro P Q
    let p := resizeEquivalence.{u',v'} P
    let q := resizeEquivalence.{u',v'} Q
    exact ⟨fun ⟨e⟩ => ⟨p.trans (e.trans q.symm)⟩,fun ⟨e⟩ => ⟨p.symm.trans (e.trans q)⟩⟩
  · intro P
    exact ⟨resize.{u,v} P,⟨(resizeEquivalence.{u',v'} _).trans (resizeEquivalence.{u,v} P)⟩⟩

theorem tensorClassesResize_forgetBraiding (x : Quotient (braidedSetoid.{max u w,max v w,w} k h)) :
    Realization.tensorClassesResize.{u,v,u',v'} k h (forgetBraiding k h x) =
      forgetBraiding k h (braidedClassesResize.{u,v,u',v'} k h x) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

end BraidedRealization

namespace RibbonRealization

variable (k h)

def ribbonClassesResize :
    Quotient (ribbonSetoid.{max u w,max v w,w} k h) ≃ Quotient (ribbonSetoid.{max u' w,max v' w,w} k h) := by
  refine quotientEquivOfCover _ _ resize.{u',v'} ?_ ?_
  · intro P Q
    have p := resize_equivalent.{u',v'} P
    have q := resize_equivalent.{u',v'} Q
    exact ⟨fun e => p.trans (RibbonStructure.EquivalentOver.trans e q.symm),
      fun e => p.symm.trans (RibbonStructure.EquivalentOver.trans e q)⟩
  · intro P
    exact ⟨resize.{u,v} P,(resize_equivalent.{u',v'} _).trans (resize_equivalent.{u,v} P)⟩

theorem braidedClassesResize_forgetRibbon (x : Quotient (ribbonSetoid.{max u w,max v w,w} k h)) :
    BraidedRealization.braidedClassesResize.{u,v,u',v'} k h (forgetRibbon k h x) =
      forgetRibbon k h (ribbonClassesResize.{u,v,u',v'} k h x) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

end RibbonRealization
end CatLib.FusionTable
