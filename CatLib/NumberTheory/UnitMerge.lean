/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:29:31 +08:00
-/
module

public import CatLib.NumberTheory.UnitEquation
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Merging terms of a proper unit equation

When `xⱼ = r xᵢ`, the two terms `aᵢ xᵢ + aⱼ xⱼ` combine to
`(aᵢ + aⱼ r) xᵢ`. A subsum of the shorter equation comes from exactly
the same indices in the original equation, with `j` restored whenever
the subsum contains `i`.

For the nonvanishing condition on projective S-unit solutions, see
Evertse, *On sums of S-units and linear recurrences*, Theorem 1.
-/

@[expose] public section
namespace CatLib.UnitEquation

/-- The subsum identity for replacing two proportional terms by one.
It is valid for arbitrary weights and values over a semiring. -/
theorem sum_merge {K I : Type*} [Semiring K] [DecidableEq I]
    (a v : I → K) {i j : I} {r : K} (hr : r * v i = v j)
    {t : Finset I} (hj : j ∉ t) :
    (∑ l ∈ t, Function.update a i (a i + a j * r) l * v l) =
      ∑ l ∈ (if i ∈ t then insert j t else t), a l * v l := by
  have term (l : I) (_ : l ∈ t) :
      Function.update a i (a i + a j * r) l * v l =
        a l * v l + if l = i then a j * v j else 0 := by
    by_cases h : l = i
    · subst l
      rw [Function.update_self, ite_eq_left rfl, add_mul, mul_assoc, hr]
    · rw [Function.update_of_ne h, ite_eq_right h, add_zero]
  rw [Finset.sum_congr rfl term, Finset.sum_add_distrib,
    Finset.sum_ite_eq' t i (fun _ => a j * v j)]
  split
  · rw [Finset.sum_insert hj, add_comm]
  · rw [add_zero]

variable {K I : Type*} [Field K] {G : Subgroup Kˣ} [DecidableEq I]
    {s : Finset I} {a : I → K} {x : I → G}

/-- A proper solution with `xⱼ / xᵢ = r` remains proper after deleting `j`
and replacing `aᵢ` by `aᵢ + aⱼ r`. In particular no new zero subsum arises. -/
theorem Proper.merge (h : Proper s a x) {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) {r : G} (hr : x j / x i = r) :
    Proper (s.erase j) (Function.update a i (a i + a j * r.val.val)) x := by
  have hv : r.val.val * value x i = value x j :=
    congrArg (fun u : G => u.val.val) ((div_eq_iff_eq_mul.mp hr).symm)
  constructor
  · rw [sum_merge a (value x) hv (Finset.notMem_erase j s),
      ite_eq_left (Finset.mem_erase.mpr ⟨hne, hi⟩), Finset.insert_erase hj]
    exact h.1
  · intro t ht htne
    have hjs : j ∉ t := fun hjt => Finset.notMem_erase j s (ht hjt)
    have hts := ht.trans (Finset.erase_subset j s)
    rw [sum_merge a (value x) hv hjs]
    split
    · exact h.2 _ (Finset.insert_subset hj hts) ⟨j, Finset.mem_insert_self _ _⟩
    · exact h.2 _ hts htne

end CatLib.UnitEquation
