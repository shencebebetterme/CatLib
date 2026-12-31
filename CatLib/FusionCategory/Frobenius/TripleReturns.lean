/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:08:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SandwichWords
public import CatLib.FusionCategory.Frobenius.ProjectiveTriangle
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Testing reducible three-strand blocks on a pair of twist eigenspaces -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Slots
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FusionCenter External
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {M : Type 1} [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) (v : Fin 4 → SimpleClass M)

/-- Either adjacent twist can be used on either side. The choices can
be made separately for each block. -/
def PairTest : Prop :=
  ∃ i j, ShortSpan.Returns (tripleAction v) (Set.range adjacent) (adjacent i) (adjacent j)

include r in
theorem block_iff_pair :
    ShortSpan.Separates (tripleAction v) (Set.range adjacent) ↔ PairTest v :=
  ⟨fun h => ⟨0,1,(ShortSpan.separates_iff_returns _ _ (triple_span r v) _ _).mp h⟩,
    fun ⟨_,_,t⟩ => (ShortSpan.separates_iff_returns _ _ (triple_span r v) _ _).mpr t⟩

include r in
theorem remaining_iff_pair : RemainingBlockTraces M ↔
    ∀ v : Fin 4 → SimpleClass M, ¬ SmallBlock v → ¬ (tripleAction v).IsIrreducible → PairTest v :=
  forall_congr' fun w => imp_congr_right fun _ => imp_congr_right fun _ => block_iff_pair r w

include r in
theorem three_iff_pair : ThreeSplitting M ↔
    ∀ v : Fin 4 → SimpleClass M, ¬ SmallBlock v → ¬ (tripleAction v).IsIrreducible → PairTest v :=
  (three_iff_remaining_traces r).trans (remaining_iff_pair r)

end CatLib.Frobenius.Disk.Slots
