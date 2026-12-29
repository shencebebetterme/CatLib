/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:12:27 +08:00
-/
module

public import CatLib.Modular.VacuumShift
public import CatLib.Classification.Modular.Pointed.Tables

/-! # The vacuum shift for the four-label toric code

The Klein form with fourth-root exponents (0, 0, 2) has two
nonidentity isotropic elements. Either one yields two inequivalent
ribbon structures with matching unmarked matrices.
-/

@[expose] public section
namespace CatLib.LowRankPointed
open CategoryTheory

theorem toricCode_vacuum_shift :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : BraidedFusionCategory ℂ C)
        (r s : RibbonStructure C), Nat.card (SimpleClass C) = 4 ∧
      r.IsModular ℂ ∧ s.IsModular ℂ ∧ FusionCenter.PositiveRibbon r ∧ ¬ FusionCenter.PositiveRibbon s ∧
      TensorCategory.HaveSameModularData ℂ r.θ s.θ ∧
        ¬ TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ := by
  have h : (Klein.table (0,0,2,0,0)).Valid :=
    Shape.representative_valid .kleinFour ⟨0,0⟩
  have iso : h.form.q Klein.x = 1 := by
    change root ((Klein.table (0,0,2,0,0)).q Klein.x) = 1
    exact root_zero
  have card : Nat.card Klein = 4 := by rw [Nat.card_eq_fintype_card]; decide
  rw [← card]
  exact h.form.vacuum_shift Klein.x (Klein.square _) iso h.metric (by decide)

end CatLib.LowRankPointed
