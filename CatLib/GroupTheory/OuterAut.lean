/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:50:26 +08:00
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-! # The outer automorphism group, shared by the actions on H² and H³ -/

@[expose] public section
noncomputable section
namespace CatLib

/-- Automorphisms carry conjugation by x to conjugation by the image of x. -/
instance innerAut_normal (G : Type*) [Group G] : (MulAut.conj (G := G)).range.Normal where
  conj_mem f hf e := by
    obtain ⟨x, rfl⟩ := hf
    refine ⟨e x, ?_⟩
    ext y
    simp [MulAut.mul_apply, MulAut.conj_apply]

/-- Outer automorphisms of a group. -/
abbrev OuterAut (G : Type*) [Group G] := MulAut G ⧸ (MulAut.conj (G := G)).range

variable {G : Type*} [Group G]

def outer (G : Type*) [Group G] : MulAut G →* OuterAut G :=
  QuotientGroup.mk' _

theorem outer_eq_one (p : MulAut G) :
    outer G p = 1 ↔ ∃ x : G, p = MulAut.conj x := by
  rw [outer,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  exact exists_congr fun _ => eq_comm

end CatLib
