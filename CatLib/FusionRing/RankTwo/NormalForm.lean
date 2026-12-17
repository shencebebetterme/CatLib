/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.PositiveBasis
public import CatLib.FusionRing.RankTwo.QuadraticAlgebra
import Mathlib.Tactic

/-! # Rank-two based rings

Section 1 of [Palcoux, rank 2](https://hexagonmath.org/2611.00641v1).
We use the distinguished integral basis to construct a ring equivalence with
the quadratic algebra having relation `X² = 1 + nX`.
-/

@[expose] public section

namespace CatLib.RankTwo

open CatLib
open scoped QuadraticAlgebra Classical

private theorem other_label {ι : Type*} [Fintype ι] (e : ι) (h : Fintype.card ι = 2) :
    ∃ x : ι, x ≠ e ∧ ∀ i : ι, i = e ∨ i = x := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
    (show (Finset.univ.erase e).card = 1 by simp [Finset.card_erase_of_mem, h])
  have hmem (i : ι) : i ≠ e ↔ i = x := by
    simpa using (show i ∈ Finset.univ.erase e ↔ i ∈ ({x} : Finset ι) by rw [hx])
  exact ⟨x, (hmem x).mpr rfl, fun i => or_iff_not_imp_left.mpr (hmem i).mp⟩

variable {ι A : Type*} [Fintype ι] [Ring A]

/-- Every rank-two unital based ring has a unique nonunit basis element, and its square
has the form `1 + nX` with `n ≥ 0`. The equivalence preserves the distinguished basis. -/
theorem based_normal_form (B : BasedRingData ι A) (e : ι) (he : B.basis e = 1)
    (h : Fintype.card ι = 2) :
    ∃ (x : ι) (n : ℕ) (f : K n ≃+* A), x ≠ e ∧ f QuadraticAlgebra.omega = B.basis x := by
  classical
  obtain ⟨x, hxe, hall⟩ := other_label e h
  have hdual : B.dual e = e := by
    apply B.basis.injective
    rw [← B.anti_basis, he, map_one]
    rfl
  have hdx : B.dual x = x := (hall _).resolve_left fun h => hxe (B.dual.injective (h.trans hdual.symm))
  let c := B.basis.repr (B.basis x * B.basis x)
  have hc : c e = 1 := by
    change B.basis.repr _ _ = _
    rw [← B.tau_mul_dual, hdual, he, mul_one, B.tau_mul, hdx, ite_eq_left rfl]
  let n := (c x).toNat
  have hnx : (n : ℤ) = c x := Int.toNat_of_nonneg (B.mul_nonneg _ _ _)
  have univ_pair : (Finset.univ : Finset ι) = {e, x} := by ext i; simp [hall i]
  have hsum := B.basis.sum_repr (B.basis x * B.basis x)
  change ∑ i, c i • B.basis i = _ at hsum
  rw [univ_pair, Finset.sum_pair hxe.symm, hc, one_smul, he, ← hnx] at hsum
  obtain ⟨f, hf⟩ := equiv_of_square B.basis e x hxe hall he n hsum.symm
  exact ⟨x, n, f, hxe, hf⟩

end CatLib.RankTwo
