/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:18:20 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Realization
public import CatLib.FusionCategory.Sphericalization.PivotCount
public import CatLib.GroupTheory.SimultaneousHeights

/-! # Corollary 1.1 for cyclic diagonal condensation

A cyclic group of order `2^(r+1)` is marked by its middle residue.
Starting with a nonpivotal category of trivial universal grading, the
resulting diagonal condensation has exactly `2^r` pivots, all of the
same slope order.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory BalancedCover
set_option backward.isDefEq.respectTransparency false

variable (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (r : ℕ)

/-- The explicit diagonal category for the pair `(ℤ/2^(r+1), 2^r)`. -/
abbrev cyclicDiagonal := diagonal C (Multiplicative (ZMod (2 ^ (r + 1))))
  (Multiplicative.ofAdd ((2 : ZMod (2 ^ (r + 1))) ^ r))
  (HeightWitness.cyclic r).sq (HeightWitness.cyclic r).central

local notation "E" => cyclicDiagonal C r

theorem cyclic_diagonal [Subsingleton (semisimpleUniversalGradingGroup ℂ C)]
    (hn : ¬ AdmitsPivotalStructure C) :
    Nat.card (SimpleClass E) = 2^(r+1) * Nat.card (SimpleClass C) ∧
    pivotalHeight E = r ∧ Nat.card (PivotalStructure E) = 2^r ∧
    ∀ p : PivotalStructure E, orderOf (pivotalSlopeAut ℂ p) = 2^r := by
  let W := HeightWitness.cyclic r
  let Γ := Multiplicative (ZMod (2 ^ (r + 1)))
  have rank : Nat.card Γ = 2^(r+1) := by simp [Γ]
  obtain ⟨card,height,_⟩ := theorem_C C W.Γ W.c W.sq W.central
  have h : pivotalHeight E = r := by
    refine height.trans ?_
    rw [(pivotalHeight_eq_top_iff C).mpr hn,W.height,min_eq_right le_top]
  refine ⟨card.trans (congrArg (· * Nat.card (SimpleClass C)) rank),h,
    pivotalHeight_exact_order E h ?_⟩
  obtain ⟨⟨e,_⟩,_⟩ := theorem_C_trivial C W.Γ W.c W.sq W.central hn
  let f : markedGroup E ≃* Γ := e
  let g := f.abelianizationCongr.trans Abelianization.equivOfComm.symm
  exact (Nat.card_congr g.toEquiv).trans rank

end CatLib.PivotalHeight
