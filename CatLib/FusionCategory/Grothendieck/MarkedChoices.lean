/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:20:06 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkingSquares
public import CatLib.FusionCategory.Grothendieck.RealizationChoices

/-! # Choices of braidings and ribbons over a marked class

Fix the underlying tensor or braided realization. Its liftable label
permutations act on the marked lifts. Each orbit corresponds to one class
of actual choices on the fixed category, up to autoequivalence. A fiber
can be empty, so these equivalences need no existence assumptions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory MulAction
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}

namespace Realization
variable (P : Realization.{u,v,w} k h)

/-- The marked braided classes inducing this particular marked tensor class. -/
abbrev braidingFiber :=
  (BraidedRealization.braidingSquare k h).fiber (Quotient.mk (markedSetoid k h) P)

/-- The acting group is the image of the tensor autoequivalence group on
simple labels, by `Realization.labelHom_range`. -/
def braidingOrbits :
    orbitRel.Quotient (stabilizer t.automorphisms (Quotient.mk (markedSetoid k h) P))
      P.braidingFiber ≃ Quotient P.braidingSetoid :=
  ((BraidedRealization.braidingSquare k h).fiberProjection _).orbitsEquiv.trans
    P.braidingClasses.symm

@[simp] theorem braidingOrbits_mk (b : BraidedCategory P.C) :
    P.braidingOrbits
        (Quotient.mk _ ⟨Quotient.mk _ (P.withBraiding b),rfl⟩) = Quotient.mk _ b :=
  P.braidingClasses.symm_apply_apply (Quotient.mk _ b)

/-- Existence of a braiding on the fixed category can be tested in the
marked fiber without allowing any change of numbering. -/
theorem braidable_iff_marked :
    Nonempty (BraidedCategory P.C) ↔ Nonempty P.braidingFiber :=
  P.braidable_iff.trans ((BraidedRealization.braidingSquare k h).nonempty_fiber_iff
    (Quotient.mk _ P)).symm

/-- The marked ribbon classes inducing this particular marked tensor class. -/
abbrev ribbonChoiceFiber :=
  (RibbonRealization.tensorSquare k h).fiber (Quotient.mk (markedSetoid k h) P)

/-- Both the braiding and the compatible twist may vary on this tensor category. -/
def ribbonChoiceOrbits :
    orbitRel.Quotient (stabilizer t.automorphisms (Quotient.mk (markedSetoid k h) P))
      P.ribbonChoiceFiber ≃ Quotient P.ribbonChoiceSetoid :=
  ((RibbonRealization.tensorSquare k h).fiberProjection _).orbitsEquiv.trans
    P.ribbonChoiceClasses.symm

@[simp] theorem ribbonChoiceOrbits_mk (r : RibbonChoices P.C) :
    P.ribbonChoiceOrbits
        (Quotient.mk _ ⟨Quotient.mk _ (P.withRibbon r),rfl⟩) = Quotient.mk _ r :=
  P.ribbonChoiceClasses.symm_apply_apply (Quotient.mk _ r)

end Realization

namespace BraidedRealization
variable (P : BraidedRealization.{u,v,w} k h)

/-- The marked ribbon classes inducing this particular marked braided class. -/
abbrev ribbonChoiceFiber :=
  (RibbonRealization.ribbonSquare k h).fiber (Quotient.mk (markedSetoid k h) P)

/-- A marked braided equivalence preserves the scalar at every label.
Consequently the marked fiber parametrizes actual ribbons on this category. -/
def ribbonFiberEquiv : RibbonStructure P.C ≃ P.ribbonChoiceFiber := by
  refine Equiv.ofBijective
    (fun r => ⟨Quotient.mk (RibbonRealization.markedSetoid k h) ⟨P,r⟩,rfl⟩) ⟨?_,?_⟩
  · intro r s e
    have a := Quotient.exact (s := RibbonRealization.markedSetoid k h)
      (a := ⟨P,r⟩) (b := ⟨P,s⟩) (congrArg Subtype.val e)
    apply RibbonStructure.eq_of_twistScalar (k := k)
    intro i
    obtain ⟨j,rfl⟩ := P.labels.surjective i
    exact a.2 j
  · rintro ⟨q,hq⟩
    obtain ⟨Q,rfl⟩ := Quotient.exists_rep q
    have a : P.Carries Q.toBraidedRealization 1 :=
      Quotient.exact (s := markedSetoid k h) (Eq.symm hq)
    obtain ⟨E,w⟩ := (P.carries_iff_labels _ _).mp a
    let r := Q.ribbon.pullback E.equiv.functor
    exact ⟨r,Subtype.ext (Quotient.sound (s := RibbonRealization.markedSetoid k h)
      ((RibbonRealization.carries_iff_labels ⟨P,r⟩ Q 1).mpr
        ⟨E,Q.ribbon.map_pullback E.equiv.functor,w⟩))⟩

/-- On actual ribbons the action permutes the simple twist scalars. -/
theorem smul_ribbonFiberEquiv_iff (r s : RibbonStructure P.C)
    (σ : stabilizer t.automorphisms (Quotient.mk (markedSetoid k h) P)) :
    σ • P.ribbonFiberEquiv r = P.ribbonFiberEquiv s ↔
      ∀ i, FusionCenter.twistScalar k r (P.labels i) =
        FusionCenter.twistScalar k s (P.labels (σ.val.val i)) := by
  have e : P.Carries P σ.val := (smul_mk_eq_iff_carries k h P P σ.val).mp σ.property
  exact Subtype.ext_iff.trans
    ((RibbonRealization.smul_mk_eq_iff_carries k h ⟨P,r⟩ ⟨P,s⟩ σ.val).trans (and_iff_right e))

/-- Only the twist varies. The acting group is the image of the braided
autoequivalence group on simple labels, by `BraidedRealization.labelHom_range`. -/
def ribbonChoiceOrbits :
    orbitRel.Quotient (stabilizer t.automorphisms (Quotient.mk (markedSetoid k h) P))
      P.ribbonChoiceFiber ≃ Quotient P.ribbonChoiceSetoid :=
  ((RibbonRealization.ribbonSquare k h).fiberProjection _).orbitsEquiv.trans
    P.ribbonChoiceClasses.symm

@[simp] theorem ribbonChoiceOrbits_mk (r : RibbonStructure P.C) :
    P.ribbonChoiceOrbits
        (Quotient.mk _ ⟨Quotient.mk _ ⟨P,r⟩,rfl⟩) = Quotient.mk _ r :=
  P.ribbonChoiceClasses.symm_apply_apply (Quotient.mk _ r)

private theorem ribbonChoice_eq_iff (r s : RibbonStructure P.C) :
    P.ribbonChoiceSetoid.r r s ↔
      (RibbonRealization.ribbonSquare k h).onFiber
        (Quotient.mk (markedSetoid k h) P) (P.ribbonFiberEquiv r) =
      (RibbonRealization.ribbonSquare k h).onFiber
        (Quotient.mk (markedSetoid k h) P) (P.ribbonFiberEquiv s) := by
  rw [Subtype.ext_iff]
  exact (Quotient.eq (r := RibbonRealization.ribbonSetoid k h)
    (x := ⟨P,r⟩) (y := ⟨P,s⟩)).symm

/-- Comparing twists suffices once the relabeling is known to lift to a
braided autoequivalence. -/
theorem ribbonChoice_iff (r s : RibbonStructure P.C) :
    P.ribbonChoiceSetoid.r r s ↔ ∃ σ : t.automorphisms, σ ∈ P.labelHom.range ∧
      ∀ i, FusionCenter.twistScalar k r (P.labels i) =
        FusionCenter.twistScalar k s (P.labels (σ.val i)) := by
  rw [P.ribbonChoice_eq_iff,((RibbonRealization.ribbonSquare k h).fiberProjection _).eq_iff,
    P.labelHom_range]
  constructor
  · rintro ⟨σ,e⟩
    exact ⟨σ.val,σ.property,(P.smul_ribbonFiberEquiv_iff r s σ).mp e⟩
  · rintro ⟨σ,m,e⟩
    exact ⟨⟨σ,m⟩,(P.smul_ribbonFiberEquiv_iff r s ⟨σ,m⟩).mpr e⟩

/-- The orbit of an actual ribbon has size equal to the index of the
permutations preserving its twists in the group of braided permutations. -/
theorem card_ribbonChoice_class (r : RibbonStructure P.C) :
    Nat.card {s // P.ribbonChoiceSetoid.r r s} =
      (RibbonRealization.mk P r).labelHom.range.relIndex P.labelHom.range := by
  let S := RibbonRealization.ribbonSquare k h
  let b := Quotient.mk (markedSetoid k h) P
  let a := P.ribbonFiberEquiv r
  have e : {s // P.ribbonChoiceSetoid.r r s} ≃
      {x // S.onFiber b x = S.onFiber b a} := by
    refine P.ribbonFiberEquiv.subtypeEquiv fun s => ?_
    exact (P.ribbonChoice_eq_iff r s).trans eq_comm
  rw [Nat.card_congr e,S.card_onFiber,RibbonRealization.labelHom_range,P.labelHom_range]
  rfl

end BraidedRealization
end CatLib.FusionTable
