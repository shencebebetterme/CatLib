/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ActionClassification
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankBounds
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankTwo
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.SixSupport

/-! # Combining the action and restriction arguments

The classification of generator triples rules out module rank eighteen
without using the center. Thus only the rank-six restriction argument
is needed for the upper bound on pairs of ranks.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction Actions
open scoped Classical MonoidalLeftAction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem hecke_algebra_profile : Row.r24.a = Model.r2.profile := by
  funext i
  revert i
  decide +kernel

/-- Two rows of the action table have the same rank exactly when their
matrix triples agree up to simultaneous relabeling and endpoint exchange. -/
theorem Actions.Model.same_rank_iff (r s : Model) :
    r.rank = s.rank ↔ r.triple.Isomorphic s.triple ∨ r.triple.exchange.Isomorphic s.triple := by
  rw [r.isomorphic_iff, r.exchange_iff]
  cases r <;> cases s <;> decide

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)

include unit fusion in
/-- Proposition 2.1, algebra criterion directly from the generator rules. -/
theorem hecke_rank_two_iff :
    GoldenRatio.HasRankTwoModule C ↔ GoldenRatio.HasAlgebra e Model.r2.profile := by
  rw [← hecke_algebra_profile]
  exact proposition2_1_algebra e (hecke_dimensions ℂ e unit fusion)

variable (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    {M : Type*} [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ] [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ X : M, IsFiniteSemisimple X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))

include unit fusion sd ss irr in
/-- The zero in the rank-eighteen row of Theorem 6.1. -/
theorem module_rank_ne_eighteen : Nat.card (SimpleClass M) ≠ 18 := by
  let := SimpleClass.fintype ℂ M
  obtain ⟨r, ⟨f, _⟩, _⟩ := theorem6_1 ℂ e unit sd fusion ss irr
  rw [← Nat.card_congr f, Nat.card_fin]
  cases r <;> decide

variable {D : Type*} [Category* D] [FusionCategory ℂ D]

include unit fusion sd ss irr in
/-- Theorem 1.1, the seven possible pairs of ranks. The central overlap
identities supply the ranks, and the only additional input required here
is the residual pivot information for the rank-six candidate. -/
theorem module_rank_pairs {v : Fin 29 → ℕ} (fixed : IsFixed v)
    (moduleRank : Nat.card (SimpleClass M) = heckeRank v)
    (dual : Nat.card (SimpleClass D) = dualRank v)
    (six : v = candidate 0 3 → Nonempty (SixPivots D)) :
    ∃! r : Row, r.moduleRank = Nat.card (SimpleClass M) ∧ r.rank = Nat.card (SimpleClass D) := by
  rw [moduleRank]
  apply rank_pairs fixed dual
  · intro h
    exact six (heckeRank_injective fixed (candidate_fixed (by decide) (by decide))
      (h.trans (rank_table 2).1.symm))
  · intro h
    exact (module_rank_ne_eighteen e unit fusion sd ss irr (moduleRank.trans h)).elim

/-- Construct the obstruction from restrictions of the 29 center simples.
Dominance and the residual Gram identity force the pivot support condition. -/
theorem six_pivots_of_restriction (X : Fin 29 → D) (p : PivotalStructure D)
    (selfDual : X 15 ≅ (X 15)ᘁ)
    (dom : ∀ i : SimpleClass D, i ≠ fusionUnitClass ℂ → ∃ j, 0 < Module.finrank ℂ (i.rep ⟶ X j))
    (gram : ∀ i j, (nonunitHomRank (X i) (X j) : ℝ) = residualGram (candidate 0 3) i j)
    (ind : ∀ i : SimpleClass D, i ≠ fusionUnitClass ℂ →
      secondIndicator p i.rep = (Module.finrank ℂ (i.rep ⟶ X 4) : ℂ)) :
    Nonempty (SixPivots D) := by
  have h (i j) : nonunitHomRank (X (sixLabel i)) (X (sixLabel j)) = sixGram i j :=
    Nat.cast_injective (R := ℝ) ((gram _ _).trans (six_pivot_gram i j))
  exact ⟨⟨p, X 9, X 4, X 15, selfDual, h 0 0, h 0 1, h 0 2, h 1 1, h 1 2, h 2 2,
    six_support X gram dom, ind⟩⟩

include unit fusion sd ss irr in
/-- Rank bound using the full restriction objects. The inputs about the center
are the fixed vector, its overlaps, the Gram identity and the indicator at
the rank-six candidate. No table of possible actions or dual ranks is assumed. -/
theorem ranks_of_restriction {v : Fin 29 → ℕ} (fixed : IsFixed v)
    (moduleRank : Nat.card (SimpleClass M) = heckeRank v)
    (dual : Nat.card (SimpleClass D) = dualRank v)
    (X : Fin 29 → D) (p : PivotalStructure D) (selfDual : X 15 ≅ (X 15)ᘁ)
    (dom : ∀ i : SimpleClass D, i ≠ fusionUnitClass ℂ → ∃ j, 0 < Module.finrank ℂ (i.rep ⟶ X j))
    (gram : ∀ i j, (nonunitHomRank (X i) (X j) : ℝ) = residualGram v i j)
    (ind : v = candidate 0 3 → ∀ i : SimpleClass D, i ≠ fusionUnitClass ℂ →
      secondIndicator p i.rep = (Module.finrank ℂ (i.rep ⟶ X 4) : ℂ)) :
    ∃! r : Row, r.moduleRank = Nat.card (SimpleClass M) ∧ r.rank = Nat.card (SimpleClass D) := by
  refine module_rank_pairs e unit fusion sd ss irr fixed moduleRank dual fun hv => ?_
  subst v
  exact six_pivots_of_restriction X p selfDual dom gram (ind rfl)

end CatLib.MoritaClassification
