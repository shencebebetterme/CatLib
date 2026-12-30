/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:46:16 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryRibbonRealization
public import CatLib.FusionCategory.Grothendieck.RibbonMarking

/-! # Unitary comparison preserving a prescribed marking

Replace a marked braided comparison by a unitary one. Polar decomposition
then makes the individual comparisons of simple representatives unitary.
The compatible unitary ribbons are automatically preserved, including
in the presence of transparent objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}

universe u v u' v'

/-- Every braided comparison of unitary realizations can be made unitary
without changing the permutation or the isomorphism classes of its images. -/
theorem UnitaryBraidedRealization.carries_iff_unitary
    (P : UnitaryBraidedRealization.{u,v} h) (Q : UnitaryBraidedRealization.{u',v'} h)
    (σ : t.automorphisms) :
    P.toBraidedRealization.Carries Q.toBraidedRealization σ ↔
      ∃ F : LinearBraidedEquivalence ℂ P.C Q.C,
        IsUnitaryMonoidalEquivalence F.equiv.functor ∧
        ∀ i, ∃ u : F.equiv.functor.obj (P.labels i).rep ≅ (Q.labels (σ.val i)).rep,
          IsUnitaryIso u := by
  constructor
  · rintro ⟨E,e⟩
    obtain ⟨F,a,_,unit,surj⟩ := Unitary.replace_braided_equivalence (C := P.C) (D := Q.C) E
    refine ⟨F,⟨F.additive,F.linear,inferInstance,unit,surj⟩,?_⟩
    intro i
    let := AdmitsLocallyFinite.ofExisting (C := Q.C) ℂ
    exact exists_unitary_iso_of_isCStarPositive PositiveDagger.cstarPositive
      ((a.app _).symm ≪≫ (e i).some)
  · rintro ⟨F,_,w⟩
    exact ⟨F,fun i => ⟨(w i).choose⟩⟩

section
attribute [local instance] BraidedFusionCategory.ofExisting

/-- Positivity alone suffices for a prescribed permutation to lift from
the braided to the ribbon comparison. -/
theorem RibbonRealization.carries_iff_of_positive
    (P : RibbonRealization.{u,v} ℂ h) (Q : RibbonRealization.{u',v'} ℂ h)
    (p : FusionCenter.PositiveRibbon P.ribbon) (q : FusionCenter.PositiveRibbon Q.ribbon)
    (σ : t.automorphisms) :
    P.Carries Q σ ↔ P.toBraidedRealization.Carries Q.toBraidedRealization σ := by
  refine ⟨fun e => e.1,fun e => ?_⟩
  obtain ⟨E,m⟩ := (BraidedRealization.carries_iff_labels _ _ _).mp e
  exact (P.carries_iff_labels Q σ).mpr ⟨E,p.map_app q _ E.equiv.fullyFaithfulFunctor,m⟩

end

/-- The compatible unitary ribbons automatically meet the positivity test. -/
theorem UnitaryRibbonRealization.carries_iff_braided
    (P : UnitaryRibbonRealization.{u,v} h) (Q : UnitaryRibbonRealization.{u',v'} h)
    (σ : t.automorphisms) :
    P.toRibbonRealization.Carries Q.toRibbonRealization σ ↔
      P.toBraidedRealization.Carries Q.toBraidedRealization σ :=
  P.toRibbonRealization.carries_iff_of_positive Q.toRibbonRealization P.positive Q.positive σ

/-- Keep the prescribed images of the simple objects under unitary replacement. -/
theorem UnitaryBraidedRealization.unitary_of_marked
    (P : UnitaryBraidedRealization h) (Q : UnitaryBraidedRealization h)
    (E : LinearBraidedEquivalence ℂ P.C Q.C)
    (mark : ∀ i, SimpleClass.equivOfEquivalence E.equiv (P.labels i) = Q.labels i) :
    ∃ F : LinearBraidedEquivalence ℂ P.C Q.C,
      IsUnitaryMonoidalEquivalence F.equiv.functor ∧
      ∀ i, ∃ u : F.equiv.functor.obj (P.labels i).rep ≅ (Q.labels i).rep, IsUnitaryIso u := by
  exact (P.carries_iff_unitary Q 1).mp
    ((P.toBraidedRealization.carries_iff_labels Q.toBraidedRealization 1).mpr ⟨E,mark⟩)

/-- A marked unitary ribbon comparison, including the actual unitary
morphisms identifying the numbered simple representatives. -/
def UnitaryRibbonRealization.MarkedEquivalent
    (P : UnitaryRibbonRealization h) (Q : UnitaryRibbonRealization h) : Prop :=
  ∃ F : LinearBraidedEquivalence ℂ P.C Q.C, IsUnitaryMonoidalEquivalence F.equiv.functor ∧
    PreservesTwist F.equiv.functor P.ribbon.θ Q.ribbon.θ ∧
    ∀ i, ∃ u : F.equiv.functor.obj (P.labels i).rep ≅ (Q.labels i).rep, IsUnitaryIso u

/-- Requiring unitary witnesses does not refine marked ribbon equivalence. -/
theorem UnitaryRibbonRealization.markedEquivalent_iff_carries
    (P : UnitaryRibbonRealization h) (Q : UnitaryRibbonRealization h) :
    P.MarkedEquivalent Q ↔ P.toRibbonRealization.Carries Q.toRibbonRealization 1 := by
  rw [P.carries_iff_braided Q,P.toUnitaryBraidedRealization.carries_iff_unitary]
  constructor
  · rintro ⟨F,u,_,w⟩
    exact ⟨F,u,w⟩
  · rintro ⟨F,u,w⟩
    exact ⟨F,u,P.positive.map_app Q.positive _ F.equiv.fullyFaithfulFunctor,w⟩

theorem UnitaryRibbonRealization.markedEquivalent_iff
    (P : UnitaryRibbonRealization h) (Q : UnitaryRibbonRealization h) :
    P.MarkedEquivalent Q ↔
      ∃ E : LinearBraidedEquivalence ℂ P.C Q.C,
        ∀ i, SimpleClass.equivOfEquivalence E.equiv (P.labels i) = Q.labels i := by
  exact (P.markedEquivalent_iff_carries Q).trans ((P.carries_iff_braided Q 1).trans
    (P.toBraidedRealization.carries_iff_labels Q.toBraidedRealization 1))

end CatLib.FusionTable
