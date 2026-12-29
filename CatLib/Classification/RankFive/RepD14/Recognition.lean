/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:33:14 +08:00
-/
module

public import CatLib.Classification.RankFive.RepD14.Choices

/-! # Recognition of the braided and ribbon dihedral categories

A marked equivalence exists exactly when the first doublet twists
agree. Forgetting the marking replaces that value with its orbit
under squaring. The orbit index selects the quadratic form on the
cyclic group of order seven used by the equivariantization model.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD14.Marking
open CategoryTheory FusionCenter TensorCategory
open RankFive.RepD14
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [b : BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [c : BraidedCategory D]
    (Q : Marking C) (P : Marking D)

theorem marked_braided_iff :
    (∃ E : LinearBraidedEquivalence ℂ C D, ∀ i,
      SimpleClass.mapEquivalence E.equiv.functor (Q.indices i) = P.indices i) ↔
      Q.braidingParameter b = P.braidingParameter c := by
  let r := Q.exists_ribbon.some
  let s := P.exists_ribbon.some
  constructor
  · rintro ⟨E,e⟩
    let := support.unique_pivot Q.table
    apply Subtype.ext
    rw [Q.braidingParameter_twist r,P.braidingParameter_twist s,
      ← twistScalar_map_equivalence r s E.equiv (r.map_of_unique_pivot s E.equiv.functor),e]
  · intro eq
    have h := (Q.based_iff_parameter P).mpr (Subtype.ext (Q.untwisted.trans P.untwisted.symm))
    obtain ⟨⟨a,t⟩,E,e,tw⟩ := h.ribbonChoices s
    have f : Q.braidingParameter a = P.braidingParameter c := by
      apply Subtype.ext
      exact (Q.braidingParameter_twist t).trans ((tw 2).trans (P.braidingParameter_twist s).symm)
    have g : a = b := Q.braidingParameter_injective (f.trans eq.symm)
    subst a
    exact ⟨E,e⟩

def braidedIndex : Fin 3 := RankFive.RepD14.tensorIndex (Q.braidingParameter b)

theorem comparison :
    Nonempty (LinearBraidedEquivalence ℂ C (action Q.braidedIndex).Model) := by
  let z := Q.braidingParameter b
  obtain ⟨e,h,q⟩ := realized_at_index z
  let K := action Q.braidedIndex
  let R : Marking K.Model := (FusionTable.Realization.ofTable ℂ laws K.Model e h).identification
  have hr : R.braidingParameter (inferInstance : BraidedCategory K.Model) = z := by
    apply Subtype.ext
    exact (R.braidingParameter_twist K.ribbon).trans q
  obtain ⟨E,_⟩ := (Q.marked_braided_iff R).mpr hr.symm
  exact ⟨E⟩

theorem braided_iff_index (t : Fin 3) :
    Nonempty (LinearBraidedEquivalence ℂ C (action t).Model) ↔ Q.braidedIndex = t := by
  refine ⟨fun h => model_separated _ _ ⟨Q.comparison.some.symm.trans h.some⟩,?_⟩
  rintro rfl
  exact Q.comparison

theorem braided_iff :
    IsBraidedEquivalent ℂ C D ↔ Q.braidedIndex = P.braidedIndex := by
  rw [isBraidedEquivalent_iff_nonempty]
  constructor
  · rintro ⟨E⟩
    exact (Q.braided_iff_index _).mp ⟨E.trans P.comparison.some⟩
  · intro e
    exact ⟨((Q.braided_iff_index _).mpr e).some.trans P.comparison.some.symm⟩

theorem ribbon_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    IsRibbonEquivalent ℂ r.θ s.θ ↔ Q.braidedIndex = P.braidedIndex := by
  let := support.unique_pivot Q.table
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (Q.braided_iff P)

theorem ribbon_iff_twist (r : RibbonStructure C) (s : RibbonStructure D) :
    IsRibbonEquivalent ℂ r.θ s.θ ↔ twistScalar ℂ r (Q.indices 2) = twistScalar ℂ s (P.indices 2) ∨
      twistScalar ℂ r (Q.indices 2) = twistScalar ℂ s (P.indices 2) ^ 2 ∨
      twistScalar ℂ r (Q.indices 2) = twistScalar ℂ s (P.indices 2) ^ 4 := by
  rw [Q.ribbon_iff P,braidedIndex,braidedIndex,index_iff,
    Q.braidingParameter_twist r,P.braidingParameter_twist s]

end CatLib.RepD14.Marking
