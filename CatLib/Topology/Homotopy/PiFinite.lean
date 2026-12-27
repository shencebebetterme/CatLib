/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1163–1164.
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Rat
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Finite `n`-groupoids

An `n`-groupoid is a homotopy `n`-type: a topological space whose homotopy groups vanish in the
degrees above `n`, at every base point.  It is finite when it has finitely many path components
and all of its homotopy groups are finite.

## Main definitions

* `Topology.IsPiFiniteOfLevel n X`: the space `X` is a finite `n`-groupoid.
-/

namespace Topology

/-- A topological space `X` is a **finite `n`-groupoid** when it is an `n`-groupoid, that is, a
homotopy `n`-type, the homotopy groups `π_k(X, x)` being trivial for every `k > n` and every
base point `x`, and moreover the set `π_0(X)` of its path components is finite and the homotopy
groups `π_k(X, x)` with `k ≥ 1` are finite for every base point `x`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.33
See more: douglas-reutter-fusion-2-categories-4-manifolds p.33 -/
structure IsPiFiniteOfLevel (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- the homotopy groups in the degrees above `n` are trivial, at every base point -/
  subsingleton_homotopyGroup (k : ℕ) (x : X) : n < k → Subsingleton (π_ k X x)
  /-- the set of path components is finite -/
  finite_zerothHomotopy : Finite (ZerothHomotopy X)
  /-- the homotopy groups in positive degrees are finite, at every base point -/
  finite_homotopyGroup (k : ℕ) (x : X) : 0 < k → Finite (π_ k X x)

/-- A topological space has **finite total homotopy** (it is **π-finite**) when it has finitely
many path components, its homotopy groups of positive degree are finite at every base point, and
they are trivial above some degree which serves for all base points.

See more: lurie-ec3 p.21
See more: teleman-five-lectures-tft p.4 -/
def IsPiFinite (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ n, IsPiFiniteOfLevel n X

/-- The **homotopy weight** of a space at a base point `x`: the alternating product
`|π₁(X, x)|⁻¹ · |π₂(X, x)| · |π₃(X, x)|⁻¹ ⋯` of the orders of the homotopy groups at `x`.

See more: teleman-five-lectures-tft p.4
See more: fhlt-tqft-compact-lie-groups p.30
Convention: the degrees are `i + 1` for natural numbers `i`; outside the spaces with finite total homotopy the value is a default, an infinite group having order `0` and a product with infinitely many factors different from `1` being `1`. -/
noncomputable def homotopyWeight (X : Type*) [TopologicalSpace X] (x : X) : ℚ :=
  ∏ᶠ i : ℕ, (Nat.card (π_ (i + 1) X x) : ℚ) ^ ((-1 : ℤ) ^ (i + 1))

/-- The **homotopy cardinality** of a space: the sum, over its path components, of the homotopy
weight at a point of the component.

See more: teleman-five-lectures-tft p.4
See more: fhlt-tqft-compact-lie-groups p.30
Convention: the point of a component is chosen, the weight not depending on it; outside the spaces with finite total homotopy the value is a default, that of `homotopyWeight` summed over the components, and `0` if infinitely many of them have non-zero weight. -/
noncomputable def homotopyCardinality (X : Type*) [TopologicalSpace X] : ℚ :=
  ∑ᶠ c : ZerothHomotopy X, homotopyWeight X c.out

end Topology
