/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 12:50:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import Mathlib.Data.Multiset.Filter

/-! # Transport of composition series by exact functors

An exact functor taking simple objects to simple objects transports
a whole filtration. In particular an equivalence preserves its
Jordan–Hölder factors with their multiplicities, with no linearity or
finite-rank hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib.ObjectCompositionSeries
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (sim : ∀ X, Simple X → Simple (F.obj X)) {X : C} (s : ObjectCompositionSeries X)

/-- Apply the functor to the individual short exact sequences. -/
def map : ∀ {X : C}, ObjectCompositionSeries X → ObjectCompositionSeries (F.obj X)
  | _, .zero h => .zero (F.map_isZero h)
  | _, .snoc S h a t => .snoc (S.map F) (h.map_of_exact F) (sim _ a) (map t)

theorem factors_map :
    (s.map F sim).factors = s.factors.map (SimpleClass.map F sim) := by
  induction s with
  | zero => simp [map, factors]
  | snoc S h a t ih =>
    let := a
    simp only [map, factors, Multiset.map_cons, SimpleClass.map_of, ih]
    rfl

theorem length_map : (s.map F sim).length = s.length := by
  rw [length, factors_map, Multiset.card_map]
  rfl

theorem count_factors_map (inj : Function.Injective (SimpleClass.map F sim))
    (i : SimpleClass C) :
    (s.map F sim).factors.count (SimpleClass.map F sim i) = s.factors.count i := by
  rw [factors_map, Multiset.count_map_eq_count' _ _ inj]

theorem map_equivalence (E : C ⥤ D) [E.IsEquivalence]
    {X : C} (s : ObjectCompositionSeries X) :
    ∃ t : ObjectCompositionSeries (E.obj X), t.length = s.length :=
  ⟨_, s.length_map E (fun X _ => simple_obj E X)⟩

end CatLib.ObjectCompositionSeries
