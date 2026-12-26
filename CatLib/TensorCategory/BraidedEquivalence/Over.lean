/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Linear braided equivalences over a fixed braided category

The comparison is monoidal. An equivalence of the targets alone need
not preserve the marked copy of the base. The base requires no scalars
and the three categories may live in different universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearBraidedEquivalence

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [CommSemiring k]
    {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [MonoidalCategory B] [BraidedCategory B]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
    [MonoidalCategory D] [BraidedCategory D] [Preadditive D] [Linear k D]
    [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear k E]

/-- Equivalence of braided extensions with a specified base. -/
def Over (i : B ⥤ C) [i.Braided] (j : B ⥤ D) [j.Braided] : Prop :=
  ∃ e : LinearBraidedEquivalence k C D, ∃ a : i ⋙ e.equiv.functor ≅ j, a.hom.IsMonoidal

namespace Over
variable {k} {i : B ⥤ C} [i.Braided] {j : B ⥤ D} [j.Braided] {l : B ⥤ E} [l.Braided]

theorem refl (i : B ⥤ C) [i.Braided] : Over k i i :=
  ⟨LinearBraidedEquivalence.refl, i.rightUnitor, inferInstanceAs i.rightUnitor.hom.IsMonoidal⟩

theorem symm (h : Over k i j) : Over k j i := by
  obtain ⟨e,a,ha⟩ := h
  let := e.equiv.inverseMonoidal
  let q := Functor.isoWhiskerRight a.symm e.equiv.inverse ≪≫
    Functor.associator i e.equiv.functor e.equiv.inverse ≪≫
    Functor.isoWhiskerLeft i e.equiv.unitIso.symm ≪≫ i.rightUnitor
  refine ⟨e.symm,q,?_⟩
  exact (inferInstance : NatTrans.IsMonoidal (Functor.whiskerRight a.inv e.equiv.inverse ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft i e.equiv.unitIso.inv ≫
    i.rightUnitor.hom))

theorem trans (h : Over k i j) (m : Over k j l) : Over k i l := by
  obtain ⟨e,a,ha⟩ := h
  obtain ⟨f,b,hb⟩ := m
  exact ⟨e.trans f,(Functor.associator i _ _).symm ≪≫
    Functor.isoWhiskerRight a f.equiv.functor ≪≫ b,
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator i _ _).inv ≫
      Functor.whiskerRight a.hom f.equiv.functor ≫ b.hom))⟩

/-- Present a marked equivalence by its forward functor. -/
theorem iff_exists_functor :
    Over k i j ↔ ∃ (F : C ⥤ D) (_ : F.Braided), F.IsEquivalence ∧ F.Additive ∧ F.Linear k ∧
      ∃ e : i ⋙ F ≅ j, NatTrans.IsMonoidal e.hom := by
  constructor
  · rintro ⟨e, t, ht⟩
    exact ⟨e.equiv.functor, e.braided, inferInstance, e.additive, e.linear, t, ht⟩
  · rintro ⟨F, b, he, ha, hl, t, ht⟩
    exact ⟨{ equiv := F.asEquivalence, braided := b, additive := ha, linear := hl }, t, ht⟩

theorem of_iso {i' : B ⥤ C} [i'.Braided] (a : i ≅ i') [NatTrans.IsMonoidal a.hom] :
    Over k i i' :=
  ⟨LinearBraidedEquivalence.refl, i.rightUnitor ≪≫ a, by
    change NatTrans.IsMonoidal (i.rightUnitor.hom ≫ a.hom)
    infer_instance⟩

theorem comp_equivalence (i : B ⥤ C) [i.Braided] (F : C ⥤ D) [F.Braided] [F.IsEquivalence]
    [F.Additive] [F.Linear k] : Over k i (i ⋙ F) :=
  iff_exists_functor.mpr ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, Iso.refl _, by
    change NatTrans.IsMonoidal (𝟙 (i ⋙ F))
    infer_instance⟩

end Over
end CatLib.LinearBraidedEquivalence
