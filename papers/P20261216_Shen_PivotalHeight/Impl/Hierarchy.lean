/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Basic
public import CatLib.FusionCategory.Sphericalization.RootFormula
public import CatLib.FusionCategory.Sphericalization.RootTower
public import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Symplectic

/-! # Theorem B, the root tower and strict hierarchy -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory

/-- Proposition 4.1 for every positive index, including odd indices. -/
theorem proposition_4_1 (C : Type*) [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (N : ℕ) [NeZero N] :
    Nat.card (SimpleClass (RootCover.Cover C N)) = 2 * N * Nat.card (SimpleClass C) ∧
    pivotalHeight (RootCover.Cover C N) = min (pivotalHeight C) (N.factorization 2 : ℕ∞) :=
  ⟨RootCover.rank C N, RootCover.height_eq_min C N⟩

/-- The universal height and rank formulas, without a rank assumption on the input. -/
theorem theorem_B {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (h : ¬ AdmitsPivotalStructure C) (r : ℕ) :
    pivotalHeight (RootCover.Cover C (2 ^ r)) = r ∧
    Nat.card (SimpleClass (RootCover.Cover C (2 ^ r))) =
      2 ^ (r+1) * Nat.card (SimpleClass C) :=
  ⟨RootCover.height C h r, RootCover.rank_pow C r⟩

/-- Use the verified Lin–Wang–Zheng example to discharge existence of an
initial nonpivotal fusion category. -/
theorem nonpivotal : ∃ M : Model, M.height = ⊤ := by
  obtain ⟨_,_,h⟩ := LinWangZheng.theorem_2_1_exists
  obtain ⟨C,c,f,⟨e⟩⟩ := h.center
  let := SimpleClass.fintype ℂ C
  exact ⟨@Model.mk C c f inferInstance, (pivotalHeight_eq_top_iff C).mpr (h.no_pivot e)⟩

/-- The root tower attains all finite heights, and its input has infinite height. -/
theorem all_heights (r : ℕ∞) : ∃ M : Model, M.height = r := by
  obtain ⟨M,h⟩ := nonpivotal
  by_cases e : r = ⊤
  · exact ⟨M,h.trans e.symm⟩
  obtain ⟨n,rfl⟩ := ENat.ne_top_iff_exists.mp e
  exact ⟨Model.mk (RootCover.Cover M.C (2 ^ n)),
    RootCover.height M.C ((pivotalHeight_eq_top_iff _).mp h) n⟩

/-- The hierarchy is strict between any two distinct cutoffs. -/
theorem hierarchy {r s : ℕ∞} (h : r < s) :
    {M : Model | M.height ≤ r} ⊂ {M : Model | M.height ≤ s} := by
  obtain ⟨M,e⟩ := all_heights s
  exact ⟨fun _ hx => le_trans hx h.le, fun he => h.not_ge (e ▸
    (show M.height ≤ r from he (show M.height ≤ s from e.le)))⟩

theorem finite_hierarchy (n : ℕ) :
    {M : Model | M.height ≤ n} ⊂ {M : Model | M.height < ⊤} ∧
    {M : Model | M.height < ⊤} ⊂ Set.univ := by
  obtain ⟨M,e⟩ := all_heights (n+1)
  obtain ⟨N,f⟩ := nonpivotal
  have lt : (n : ℕ∞) < n + 1 := by exact_mod_cast Nat.lt_succ_self n
  have fin : (n : ℕ∞) + 1 < ⊤ := by exact_mod_cast ENat.natCast_lt_top (n+1)
  refine ⟨⟨fun _ hx => lt_of_le_of_lt hx (lt.trans fin), ?_⟩, ⟨Set.subset_univ _,?_⟩⟩
  · intro he
    exact lt.not_ge (e.ge.trans (he (show M.height < ⊤ from e.le.trans_lt fin)))
  · exact fun hN => (show N.height < ⊤ from hN (Set.mem_univ N)).ne f

end CatLib.PivotalHeight
