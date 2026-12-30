/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:24:18 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkedChoices
public import CatLib.FusionCategory.Grothendieck.MarkingData

/-! # The two indices for braided and modular data symmetries

Write `B` for the permutations lifted by braided autoequivalences and
`D` for the permutations preserving the modular data. When the S-matrix
is invertible in characteristic zero, the ribbon symmetries have image
`B ⊓ D`. Its two indices answer different questions. The index in `B`
counts the orbit of the ribbon, while the index in `D` measures failure
of data symmetries to lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.RibbonRealization
open CategoryTheory MulAction
attribute [local instance] BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
  (P : RibbonRealization.{u,v,w} k h)

/-- The index of ribbon-preserving autoequivalences is detected on
simple labels even for a degenerate braiding. -/
theorem index_autoSubgroup :
    (P.ribbon.autoSubgroup k).index =
      P.labelHom.range.relIndex P.toBraidedRealization.labelHom.range := by
  let e : orbit (BraidedAutEquivClass k P.C) P.ribbon ≃
      {s // P.toBraidedRealization.ribbonChoiceSetoid.r P.ribbon s} :=
    Equiv.subtypeEquivRight fun s => RibbonStructure.mem_ribbon_orbit P.ribbon s
  exact (Subgroup.index_eq_card _).trans
    ((Nat.card_congr ((orbitEquivQuotientStabilizer _ P.ribbon).symm.trans e)).trans
      (P.toBraidedRealization.card_ribbonChoice_class P.ribbon))

variable [CharZero k] (m : P.ribbon.IsModular k)
include m

/-- The index in the braided image measures the orbit of the actual ribbon. -/
theorem index_ribbon_of_modular :
    (P.ribbon.autoSubgroup k).index =
      (P.dataLabelHom m).range.relIndex P.toBraidedRealization.labelHom.range := by
  rw [P.index_autoSubgroup,P.labelHom_range_eq_inf_data m,Subgroup.inf_relIndex_left]

/-- The reverse relative index is the index of liftable data automorphisms
in the whole data automorphism group. -/
theorem index_autoToData :
    (P.ribbon.autoToData k).range.index =
      P.toBraidedRealization.labelHom.range.relIndex (P.dataLabelHom m).range := by
  rw [← Subgroup.relIndex_top_right,
    ← Subgroup.relIndex_map_map_of_injective _ _ (P.dataLabelHom_injective m),
    Subgroup.map_top,← MonoidHom.range_comp,P.dataLabelHom_comp_autoToData m,
    P.labelHom_range_eq_inf_data m,Subgroup.inf_relIndex_right]

theorem ribbon_fixed_iff :
    (∀ a : BraidedAutEquivClass k P.C, a • P.ribbon = P.ribbon) ↔
      P.toBraidedRealization.labelHom.range ≤ (P.dataLabelHom m).range := by
  rw [← Subgroup.relIndex_eq_one,← P.index_ribbon_of_modular m,
    Subgroup.index_eq_one,Subgroup.eq_top_iff']
  rfl

theorem all_data_lift_iff :
    (∀ e : ModularDataEquiv k P.ribbon P.ribbon, e.Lifts) ↔
      (P.dataLabelHom m).range ≤ P.toBraidedRealization.labelHom.range := by
  rw [← Subgroup.relIndex_eq_one,← P.index_autoToData m,
    Subgroup.index_eq_one,Subgroup.eq_top_iff']
  exact forall_congr' fun e => (P.ribbon.mem_range_autoToData e).symm

/-- Equality requires both directions, without a faithfulness hypothesis
on the action of braided autoequivalences. -/
theorem label_ranges_eq_iff :
    P.toBraidedRealization.labelHom.range = (P.dataLabelHom m).range ↔
      (∀ a : BraidedAutEquivClass k P.C, a • P.ribbon = P.ribbon) ∧
      (∀ e : ModularDataEquiv k P.ribbon P.ribbon, e.Lifts) := by
  rw [le_antisymm_iff,P.ribbon_fixed_iff m,P.all_data_lift_iff m]

end CatLib.FusionTable.RibbonRealization
