/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:17:48 +08:00
-/
module

public import CatLib.Models.RankFour.GroupRank
public import CatLib.Classification.RankFour.Braiding.Integral
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.FusionCategory.Symmetric.IntegerSpherical

/-! # The two nonpointed integral representation rows in rank four -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionTable FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
local instance (G : Type) [Group G] [Finite G] : NeZero (Nat.card G : ℂ) :=
  ⟨by exact_mod_cast Nat.card_pos.ne'⟩

/-- An identification of the dihedral representation table, including
its unit and both degree-two irreducibles. -/
theorem repD10_table :
    ∃ e : Fin 4 ≃ SimpleClass (FDRep ℂ (DihedralGroup 5)),
      categoryTable ℂ e = Model.repD10.table := by
  apply table_of_integral_ten repD10_rank (integral_of_symmetric_over ℂ)
  rw [globalFPDim,DihedralGroup.nat_card]
  norm_num

/-- An identification of the alternating representation table, with
the three-dimensional irreducible first among the nonunit labels. -/
theorem repA4_table :
    ∃ e : Fin 4 ≃ SimpleClass (FDRep ℂ (alternatingGroup (Fin 4))),
      categoryTable ℂ e = Model.repA4.table := by
  apply table_of_integral_twelve repA4_rank (integral_of_symmetric_over ℂ)
  rw [globalFPDim,alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)]
  norm_num

/-- The usual symmetric structure and the trivial twist on Rep(D₁₀). -/
def repD10_ribbon : RibbonRealization.{1,0} ℂ Model.repD10.table_laws :=
  RibbonRealization.ofTable ℂ _ _ repD10_table.choose repD10_table.choose_spec
    (symmetricRibbon _)

/-- The usual symmetric structure and the trivial twist on Rep(A₄). -/
def repA4_ribbon : RibbonRealization.{1,0} ℂ Model.repA4.table_laws :=
  RibbonRealization.ofTable ℂ _ _ repA4_table.choose repA4_table.choose_spec
    (symmetricRibbon _)

end CatLib.RankFour
