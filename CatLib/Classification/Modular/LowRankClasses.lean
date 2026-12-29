/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:26:55 +08:00
-/
module

public import CatLib.Classification.Modular.LowRankRows
public import CatLib.Classification.Modular.StandardClasses

/-!
# Braided and ribbon classes of modular categories in ranks two through five

The complete list by fusion rules decomposes both quotients. The object
universe is arbitrary. For the numerical counts we use objects in Type 1
and morphisms in Type, the universes of the standard models.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u
variable {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5)

/-- Equivalence classes preserving the ribbon, split by fusion rule. -/
def ribbonClasses :
    ModularRankModel.Classes.{u} n ≃
      Σ i, Quotient (RibbonRealization.modularSetoid.{u,0} (rows n i).laws) :=
  ModularRankModel.classesEquiv (rows n) (rank lo hi) (separated lo hi) (model_cover lo hi)

/-- The same classification when only the braiding has to be preserved. -/
def braidedClasses :
    ModularRankModel.BraidedClasses.{u} n ≃
      Σ i, Quotient (RibbonRealization.underlyingBraidedSetoid.{u,0} (rows n i).laws) :=
  ModularRankModel.braidedClassesEquiv (rows n) (rank lo hi) (separated lo hi) (model_cover lo hi)

/-- Counts up to linear braided and linear ribbon equivalence, in that order. -/
def counts (n : ℕ) : ℕ × ℕ :=
  (Nat.card (ModularRankModel.BraidedClasses.{1} n),Nat.card (ModularRankModel.Classes.{1} n))

/-- The same counts apply at every object universe. For arbitrary morphism
universes, `ModularRankModel.ribbonClassOf` and `braidedClassOf` test
equivalence in the same standard quotients. -/
theorem counts_universe (n : ℕ) :
    (Nat.card (ModularRankModel.BraidedClasses.{u} n),Nat.card (ModularRankModel.Classes.{u} n)) =
      counts n :=
  Prod.ext (Nat.card_congr (ModularRankModel.braidedClassesResize.{u,1} n))
    (Nat.card_congr (ModularRankModel.classesResize.{u,1} n))

/-- The contribution of one fusion rule to both counts. -/
def entryCounts (a : Entry) : ℕ × ℕ :=
  (Nat.card (Quotient (RibbonRealization.underlyingBraidedSetoid.{1,0} a.laws)),
   Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} a.laws)))

/-- When each nondegenerate realization admits a ribbon, the first count
can be taken directly on nondegenerate realizations. -/
theorem entryCounts_of {a : Entry} {b m : ℕ}
    (r : ∀ P : BraidedRealization.Nondegenerate.{1,0} a.laws, Nonempty (RibbonStructure P.val.C))
    (hb : Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} a.laws)) = b)
    (hm : Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} a.laws)) = m) :
    entryCounts a = (b,m) :=
  Prod.ext ((Nat.card_congr (RibbonRealization.underlyingBraidedEquiv a.laws r)).trans hb) hm

include lo hi in
/-- An exhaustive sum over distinct rules. An entry need not have a
unique realization. -/
theorem counts_eq_sum : counts n = ∑ i, entryCounts (rows n i) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact ModularRankModel.card_braided_eq_sum _ (rank lo hi) (separated lo hi) (model_cover lo hi)
  · rw [Prod.snd_sum]
    exact ModularRankModel.card_eq_sum _ (rank lo hi) (separated lo hi) (model_cover lo hi)

/-- A nonzero count certifies that the row is realized by an actual
modular category, with the declared multiplication table. -/
theorem realizable_of_ne_zero (a : Entry) (h : (entryCounts a).2 ≠ 0) :
    Nonempty (RibbonRealization.Modular.{1,0} a.laws) := by
  change Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} a.laws)) ≠ 0 at h
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  exact ⟨x.out⟩

end CatLib.LowRankModular
