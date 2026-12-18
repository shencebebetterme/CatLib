/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:30:27 +08:00
-/
module

public import CatLib.FusionCategory.Core.Characteristic

/-! # Tannakian subcategories containing entire orbits -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]

theorem WeaklyAnisotropic.orbit (w : WeaklyAnisotropic k C)
    {S : ClosedSimpleClasses k C} (t : S.Tannakian) {X : C} [Simple X]
    (h : ∀ e : LinearBraidedEquivalence k C C, S.property (e.equiv.functor.obj X)) :
    Nonempty (X ≅ 𝟙_ C) := by
  let L (e : LinearBraidedEquivalence k C C) := comapEquivalence k e.equiv S
  let T : ClosedSimpleClasses k C :=
    { mem := fun i => ∀ e, (L e).mem i
      unit := fun e => (L e).unit
      dual := fun i hi e => (L e).dual i (hi e)
      mul := fun i j l hi hj p e => (L e).mul i j l (hi e) (hj e) p }
  have iff (Y : C) : T.property Y ↔ ∀ e : LinearBraidedEquivalence k C C,
      S.property (e.equiv.functor.obj Y) := by
    simp only [← comapEquivalence_property k]
    exact ⟨fun p e i d => p i d e,fun p i d e => p e i d⟩
  have le : T ≤ S := (property_le_iff ..).mp fun Y hy => (iff Y).mp hy .refl
  have ch : T.Characteristic := by
    intro e
    apply le_antisymm <;> apply (property_le_iff ..).mp <;> intro Y hy
    · apply (iff Y).mpr
      intro f
      have j := (iff _).mp ((comapEquivalence_property k e.equiv T Y).mp hy) (e.symm.trans f)
      exact S.property.prop_of_iso (f.equiv.functor.mapIso (e.equiv.unitIso.symm.app Y)) j
    · exact (comapEquivalence_property k e.equiv T Y).mpr
        ((iff _).mpr fun f => (iff Y).mp hy (e.trans f))
  have m := (iff X).mpr h
  rw [w T ch (t.of_le le),bottom_eq_trivial] at m
  have eq : SimpleClass.of X = fusionUnitClass k :=
    m _ ⟨(SimpleClass.repOfIso X).hom,(isIso_iff_nonzero _).mp inferInstance⟩
  exact ⟨(SimpleClass.repOfIso X).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq) ≪≫
    fusionUnitClassRepIso k⟩

end CatLib.ClosedSimpleClasses
