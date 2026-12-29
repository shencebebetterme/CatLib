/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:00:57 +08:00
-/
module

public import CatLib.Classification.RankFour.Sphericality
public import CatLib.Classification.Modular.LowRankRows
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.Symmetric.IntegerSpherical
public import CatLib.Modular.MugerCriterion

/-!
# Transparent labels in the rank-four catalogue

Every rank-four fusion category admits a spherical structure. Hence a
braided realization whose table is outside the modular list must have a
nonunit transparent simple. Its FP dimension is necessarily an integer.
-/

@[expose] public section
namespace CatLib.RankFour.Model
open CategoryTheory FusionTable ClosedSimpleClasses FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  (m : Model) (e : Fin 4 ≃ SimpleClass C) (h : categoryTable ℂ e = m.table)
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)

include h in
/-- Outside the five modular rows, some nontrivial label must be transparent. -/
theorem nonunit_transparent (outside : ∀ i, LowRankModular.four i ≠ m) :
    ∃ i, i ≠ 0 ∧ (Z).mem (e i) := by
  let := Fintype.ofEquiv _ e
  have unit := (m.table_laws.simple_labels ℂ e h).1
  have rank : Nat.card (SimpleClass C) = 4 := by
    rw [Nat.card_eq_fintype_card,← Fintype.card_congr e,Fintype.card_fin]
  by_contra! none
  have nd : IsMugerNondegenerate C := by
    apply (isMugerNondegenerate_iff ℂ).mpr
    intro i hi
    obtain ⟨a,rfl⟩ := e.surjective i
    by_cases ha : a = 0
    · exact ha ▸ unit
    exact (none a ha ((transparent_iff_simple ℂ _).mpr hi)).elim
  obtain ⟨p,hp⟩ := spherical_of_rank_four rank
  let r := ribbonOfSphericalPivot ℂ p hp
  have hm := r.isModular_iff_isMugerNondegenerate.mpr nd
  obtain ⟨i,hi⟩ := LowRankModular.cover (by decide : 2 ≤ 4) (by decide : 4 ≤ 5) hm rank
  have word : Relabels (categoryRule ℂ C) m.table := by
    rw [←h]
    exact (categoryTable_relabels ℂ e).symm
  exact outside i (eq_of_table_isomorphic (hi.symm.trans word))

/-- Any transparent simple has integral FP dimension, with no assumptions
on the choice of spherical structure. -/
theorem transparent_integral (i : SimpleClass C) (hi : (Z).mem i) :
    ∃ n : ℤ, fusionFPDim ℂ i.rep = n := by
  let := SimpleClass.fintype ℂ C
  let X : (Z).Category := ⟨i.rep, ((Z).simple_rep i).mpr hi⟩
  obtain ⟨n,eq⟩ := integral_of_symmetric_over ℂ X
  exact ⟨n, ((Z).fpDim_obj X).symm.trans eq⟩

include h in
/-- The transparent labels are closed under each nonzero product entry. -/
theorem transparent_summand (i j k : Fin 4)
    (hi : (Z).mem (e i)) (hj : (Z).mem (e j)) (hk : m.table i j k ≠ 0) :
    (Z).mem (e k) :=
  (Z).mul _ _ _ hi hj (show categoryTable ℂ e i j k ≠ 0 by rw [h]; exact hk)

end CatLib.RankFour.Model
