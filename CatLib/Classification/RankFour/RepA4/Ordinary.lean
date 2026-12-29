/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:49:24 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Classes
public import CatLib.Models.RankFour.GroupRepresentations

/-! # Identifying the ordinary representation category of A₄

The symmetric triality model agrees, as a ribbon category, with finite
dimensional representations of the alternating group on four letters.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory TensorCategory FusionCenter FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
local notation "T" => RankFour.Model.repA4.table
local instance : NeZero (Nat.card (alternatingGroup (Fin 4)) : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

abbrev Ordinary := FDRep ℂ (alternatingGroup (Fin 4))

theorem ordinary_parameter : ribbonInvariant repA4_ribbon = 1 :=
  (symmetric_iff repA4_table.choose_spec (symmetricRibbon Ordinary)).mp
    (fun _ _ => centralizes_of_symmetric _ _)

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
include h

theorem ordinary_iff : IsBraidedEquivalent ℂ C Ordinary ↔ ∀ X Y : C, Centralizes X Y := by
  rw [braided_iff_symmetry h repA4_table.choose_spec]
  have sym : ∀ X Y : Ordinary, Centralizes X Y := fun _ _ => centralizes_of_symmetric _ _
  simp [sym]

theorem ordinary_ribbon_iff (r : RibbonStructure C) :
    IsRibbonEquivalent ℂ r.θ (symmetricRibbon Ordinary).θ ↔ twistScalar ℂ r (e 1) = 1 := by
  let := unique_pivot h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ (symmetricRibbon Ordinary)).trans
    ((ordinary_iff h).trans (symmetric_iff h r))

end

theorem model_ordinary_iff (b : Bool) :
    IsBraidedEquivalent ℂ (Model b) Ordinary ↔ b = false :=
  (ordinary_iff (table b)).trans (model_symmetric_iff b)

theorem model_ordinary_ribbon :
    IsRibbonEquivalent ℂ (triality false).ribbon.θ (symmetricRibbon Ordinary).θ := by
  rw [ordinary_ribbon_iff (table false),triplet_twist]
  rfl

end CatLib.RankFour.RepA4
