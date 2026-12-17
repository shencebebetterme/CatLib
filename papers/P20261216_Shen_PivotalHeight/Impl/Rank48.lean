/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:19:30 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.LinZheng
public import papers.P20261216_Shen_PivotalHeight.Impl.CyclicDiagonal

/-! # The cyclic diagonals on the Lin–Zheng example, Corollary 1.1 -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The same rank-48 input works for all cyclic markings. -/
theorem corollary_1_1_cyclic :
    ∃ M : Model, M.rank = 48 ∧ M.height = ⊤ ∧ Subsingleton M.group ∧
      ∀ r : ℕ, let E := cyclicDiagonal M.C r
               Nat.card (SimpleClass E) = 2^(r+1) * 48 ∧ pivotalHeight E = r ∧
               Nat.card (PivotalStructure E) = 2^r ∧
               ∀ p : PivotalStructure E, orderOf (pivotalSlopeAut ℂ p) = 2^r := by
  obtain ⟨M,rank,ht,group,_⟩ := proposition_10_5_equality
  let : Subsingleton (semisimpleUniversalGradingGroup ℂ M.C) := group
  refine ⟨M,rank,ht,group,fun r => ?_⟩
  obtain ⟨d,h⟩ := cyclic_diagonal M.C r ((pivotalHeight_eq_top_iff _).mp ht)
  exact ⟨d.trans (congrArg (2^(r+1) * ·) rank),h⟩

end CatLib.PivotalHeight
