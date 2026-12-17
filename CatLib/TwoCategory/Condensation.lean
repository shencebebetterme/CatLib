/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:05:28 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Cat

/-! # 2-condensations and separable monads

* `Condensation.Basic` defines a 2-condensation, its nonunital monad and
  the notion of splitting. Coassociativity follows from the Frobenius
  relations and specialness.
* `Condensation.Induced` constructs the monad induced by a condensation
  and proves that the target splits it.
* `Condensation.Separable` treats unital separable monads and adjunctions
  with split counits.
* `Condensation.Splitting` recovers the triangle identities from a unit
  on a split condensation. In a condensation complete bicategory this
  characterizes the monads admitting a separable splitting.
* `Condensation.Cat` constructs the Eilenberg–Moore splitting for any
  separable monad in `Cat` in compatible universes, preserving the
  specified section.
-/
