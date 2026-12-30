/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:46:16 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryRibbonRealization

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

/-- Keep the prescribed images of the simple objects under unitary replacement. -/
theorem UnitaryBraidedRealization.unitary_of_marked
    (P : UnitaryBraidedRealization h) (Q : UnitaryBraidedRealization h)
    (E : LinearBraidedEquivalence ℂ P.C Q.C)
    (mark : ∀ i, SimpleClass.equivOfEquivalence E.equiv (P.labels i) = Q.labels i) :
    ∃ F : LinearBraidedEquivalence ℂ P.C Q.C,
      IsUnitaryMonoidalEquivalence F.equiv.functor ∧
      ∀ i, ∃ u : F.equiv.functor.obj (P.labels i).rep ≅ (Q.labels i).rep, IsUnitaryIso u := by
  obtain ⟨F,a,_,unit,surj⟩ := Unitary.replace_braided_equivalence E
  refine ⟨F,⟨F.additive,F.linear,inferInstance,unit,surj⟩,?_⟩
  intro i
  let := AdmitsLocallyFinite.ofExisting (C := Q.C) ℂ
  exact exists_unitary_iso_of_isCStarPositive PositiveDagger.cstarPositive
    ((a.app _).symm ≪≫ (SimpleClass.mapRepIso E.equiv.functor (P.labels i)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (mark i)))

/-- A marked unitary ribbon comparison, including the actual unitary
morphisms identifying the numbered simple representatives. -/
def UnitaryRibbonRealization.MarkedEquivalent
    (P : UnitaryRibbonRealization h) (Q : UnitaryRibbonRealization h) : Prop :=
  ∃ F : LinearBraidedEquivalence ℂ P.C Q.C, IsUnitaryMonoidalEquivalence F.equiv.functor ∧
    PreservesTwist F.equiv.functor P.ribbon.θ Q.ribbon.θ ∧
    ∀ i, ∃ u : F.equiv.functor.obj (P.labels i).rep ≅ (Q.labels i).rep, IsUnitaryIso u

theorem UnitaryRibbonRealization.markedEquivalent_iff
    (P : UnitaryRibbonRealization h) (Q : UnitaryRibbonRealization h) :
    P.MarkedEquivalent Q ↔
      ∃ E : LinearBraidedEquivalence ℂ P.C Q.C,
        ∀ i, SimpleClass.equivOfEquivalence E.equiv (P.labels i) = Q.labels i := by
  constructor
  · rintro ⟨F,_,_,labels⟩
    refine ⟨F,fun i => ?_⟩
    obtain ⟨u,_⟩ := labels i
    exact SimpleClass.eq_of_iso (SimpleClass.mapRepIso F.equiv.functor (P.labels i) ≪≫ u)
  rintro ⟨E,labels⟩
  obtain ⟨F,unit,iso⟩ := P.toUnitaryBraidedRealization.unitary_of_marked
    Q.toUnitaryBraidedRealization E labels
  exact ⟨F,unit,P.positive.map_app Q.positive _ F.equiv.fullyFaithfulFunctor,iso⟩

end CatLib.FusionTable
