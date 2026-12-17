/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:51:04 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Basic
public import CatLib.FusionCategory.Grading.SlopeRank

/-! # Proposition 10.1. A lower bound from the slope grading -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory
open scoped Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every homogeneous component of every faithful grading contains two
or more simple classes. The total rank is at least twice the minimum
slope order. -/
theorem proposition_10_1 {r : ℕ} (hr : 0 < r) (h : pivotalHeight C = r) :
    (∀ {G : Type*} [Group G] (γ : FusionGrading ℂ C G), γ.IsFaithful →
      ∀ g, 2 ≤ Nat.card (SimpleClass (γ.Component g))) ∧
    2 ^ (r+1) ≤ Nat.card (SimpleClass C) := by
  refine ⟨?_, rank_lower_of_pivotalHeight hr h⟩
  intro G _ γ hf
  obtain ⟨p,_⟩ := (pivotalHeight_min_order C h).1
  have ns : ¬ AdmitsSphericalStructure C := fun s =>
    (Nat.cast_pos.mpr hr : 0 < (r : ℕ∞)).ne (h.symm.trans ((pivotalHeight_eq_zero_iff C).mpr s)).symm
  exact γ.two_le_rank_component hf p ns

end CatLib.PivotalHeight
