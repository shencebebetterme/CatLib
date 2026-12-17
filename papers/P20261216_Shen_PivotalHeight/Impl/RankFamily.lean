/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:04:55 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.RankFormulas
public import papers.P20261216_Shen_PivotalHeight.Impl.Pointed

/-! # Theorem 10.6 for the diagonal gluing of the cyclic metric category

The third factor, its algebra, all four local branches and the lifted
involution are fixed explicitly. The remaining input describes the gluing
to the two Lin–Zheng factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CyclicMetric
set_option maxRecDepth 3600
set_option maxHeartbeats 600000
attribute [local instance] CyclicMetric.braidedFusion commutative localFusion

/-- The gluing data in (10.1) for a specified cyclic third factor. -/
abbrev CyclicBlocks (N : ℕ) [NeZero N] :=
  Blocks (M := model N) (R := (regular N).X) (numbering N)

/-- The four weights in the Lin–Zheng table and the twist of the glued blocks. -/
structure CyclicGluing (N : ℕ) [NeZero N] where
  B : CyclicBlocks N
  left : ∀ i, Module.finrank ℂ (B.H i ⟶ B.H i) = Blocks.weight i
  signs : ∀ i, B.r.θ.hom.app (B.prod.F.obj (B.H i) ⊗
    B.prod.G.obj ((numbering N i).rep.obj.A)) =
    ((-1 : ℂ)^i.val) • 𝟙 (B.prod.F.obj (B.H i) ⊗ B.prod.G.obj ((numbering N i).rep.obj.A))

theorem CyclicGluing.matches {N : ℕ} [NeZero N] (G : CyclicGluing N) :
    G.B.Matches (connected N) (generator N ^ 2) := by
  intro i
  rw [CyclicMetric.character N i, ← inv_pow, inv_neg, inv_one]
  exact G.signs i

/-- Theorem 10.6. Compute the rank, height, number of pivots and the
order of every slope on the specified glued category, including at n = 0. -/
theorem theorem_10_6 (n : ℕ) (G : CyclicGluing (2^n)) :
    G.B.boundary.rank = 24 * 2^n ∧ G.B.boundary.height = n ∧
    Nat.card (PivotalStructure G.B.boundary.C) = 2^n ∧
    ∀ p : PivotalStructure G.B.boundary.C, orderOf (pivotalSlopeAut ℂ p) = 2^n := by
  let N := 2^n
  let : NeZero N := by dsimp [N]; infer_instance
  have sq : (generator N ^ 2) ^ 2 = 1 := by
    exact orderOf_dvd_iff_pow_eq_one.mp (secondOrder N).dvd
  have lifts := (G.B.bounds (connected N) _ sq G.matches).1
  refine ⟨?_,lifts.height (n := n) (counting N) (squareOrder N rfl)⟩
  rw [← Blocks.sum_weight]
  refine weighted_rank G.B.prod G.B.lag G.B.H (PivotalHeight.branch (M := model N)
    (R := (regular N).X) (numbering N)) G.B.dec Blocks.weight N ?_ ?_
  · intro i j nz
    by_cases eq : i = j
    · subst j
      exact G.left i
    exact (nz ((matrix N i j).trans (by simp [eq]))).elim
  · intro i
    change ∑ j, Module.finrank ℂ ((numbering N i).rep.obj.A ⟶ (numbering N j).rep.obj.A) = N
    simp [matrix]

/-- Existence formulation with the same gluing input. -/
theorem rank_family (glue : ∀ n : ℕ, Nonempty (CyclicGluing (2^n))) (n : ℕ) :
    ∃ C : Model, C.rank = 24 * 2^n ∧ C.height = n ∧
      Nat.card (PivotalStructure C.C) = 2^n ∧
      ∀ p : PivotalStructure C.C, orderOf (pivotalSlopeAut ℂ p) = 2^n := by
  obtain ⟨G⟩ := glue n
  exact ⟨G.B.boundary,theorem_10_6 n G⟩

end CatLib.PivotalHeight
