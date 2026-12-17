/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Basic
public import papers.P20261216_Shen_PivotalHeight.Impl.SeedDimension
public import CatLib.FusionCategory.Grading.TrivialOfCenter

/-! # A nonpivotal seed with trivial universal grading

The symplectic center example of Lin–Wang–Zheng has no nontrivial
invertible objects. The order of the grading group of every realization
is a power of two, so its characters force the group to be trivial. -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory LinWangZheng
set_option backward.isDefEq.respectTransparency false

theorem seed : ∃ M : Model, M.height = ⊤ ∧ Subsingleton M.group := by
  obtain ⟨σ, hs, h⟩ := theorem_2_1_exists
  obtain ⟨C, c, f, ⟨e⟩⟩ := h.center
  let := SimpleClass.fintype ℂ C
  refine ⟨@Model.mk C c f inferInstance, (pivotalHeight_eq_top_iff C).mpr (h.no_pivot e), ?_⟩
  exact trivial_grading_of_center C 2 Nat.prime_two 24
    ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans (grading_square_dvd e))
    (center_invertible hs e)

end CatLib.PivotalHeight
