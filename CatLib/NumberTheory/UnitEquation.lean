/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:28:49 +08:00
-/
module

public import CatLib.NumberTheory.RankUnitEquation

/-!
# Weighted proper equations in a multiplicative subgroup

A proper solution to `∑ᵢ aᵢ xᵢ = 1` has no nonempty vanishing subsum.
Using finite supports in a fixed ambient type lets us pass to smaller
equations without renumbering variables.

See Evertse, *On sums of S-units and linear recurrences*, and Bruillard,
Ng, Rowell and Wang, *Rank-finiteness for modular categories*, §3.2.
-/

@[expose] public section
namespace CatLib.UnitEquation
open scoped BigOperators

variable {K I : Type*} [Field K] {G : Subgroup Kˣ}

/-- The underlying field element of the `i`-th unit. -/
def value (x : I → G) (i : I) : K := (x i).val.val

theorem value_ne_zero (x : I → G) (i : I) : value x i ≠ 0 := (x i).val.ne_zero

/-- A solution of the weighted equation without any nonempty vanishing subsum. -/
def Proper (s : Finset I) (a : I → K) (x : I → G) : Prop :=
  (∑ i ∈ s, a i * value x i) = 1 ∧
    ∀ t : Finset I, t ⊆ s → t.Nonempty → (∑ i ∈ t, a i * value x i) ≠ 0

@[simp] theorem proper_one_iff [Fintype I] {x : I → G} :
    Proper Finset.univ (fun _ => (1 : K)) x ↔ x ∈ properUnitSolutions G I := by
  simp [Proper, properUnitSolutions, value]

/-- The linear covering conclusion used in the subspace theorem argument.
The cover applies to all solutions with at least two terms, including ones
with zero subsums. The conclusion gives no bound on the number of points
in any of the hyperplanes. -/
def HyperplaneCover (G : Subgroup Kˣ) (I : Type*) : Prop :=
  ∀ (s : Finset I), 1 < s.card → ∀ a : I → K, (∀ i ∈ s, a i ≠ 0) →
    ∃ L : Set (I → K), L.Finite ∧ ∀ x : I → G, (∑ i ∈ s, a i * value x i) = 1 →
      ∃ b ∈ L, (∃ i ∈ s, b i ≠ 0) ∧ ∑ i ∈ s, b i * value x i = 0

end CatLib.UnitEquation
