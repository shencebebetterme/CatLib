/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:49:57 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Corners
public import CatLib.CategoryTheory.Monoidal.TensorLinkPowers

/-! # Reading the support of tensor powers from the fusion graph -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower.Occurs
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
local notation "o" => fusionUnitClass (C:=C) ℂ
variable {m : ℕ} {x i : SimpleClass C}

theorem zero : Occurs (tower x.rep 0) i ↔ i = (o) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  rw [occurs_iff,tower,finrank_hom_simple_simple ℂ,← SimpleClass.of_eq_iff,SimpleClass.of_rep]
  change 0 < (if i = (o) then (1:ℕ) else 0) ↔ _
  split <;> simp_all

theorem step : Occurs (tower x.rep (m+1)) i ↔
    ∃ j, Occurs (tower x.rep m) j ∧ Edge x.rep j i := by
  let := SimpleClass.fintype ℂ C
  rw [occurs_iff]
  change 0 < Module.finrank ℂ (i.rep ⟶ (tensorRight x.rep).obj (tower x.rep m)) ↔ _
  rw [hom_finrank_map_eq_sum_simples]
  simp_rw [Edge,occurs_iff]
  rw [Nat.pos_iff_ne_zero,Ne,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ,forall_const,mul_eq_zero,Nat.pos_iff_ne_zero]
  push Not
  rfl

end CatLib.BraidTower.Occurs
