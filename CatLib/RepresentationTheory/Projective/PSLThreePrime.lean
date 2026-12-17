/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:51:55 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.PSLPrime
public import CatLib.GroupTheory.PSLThreeCriterion
public import CatLib.GroupTheory.PSLThreeSmallIndex
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Howlett–Isaacs Theorem 2.1 for all finite simple groups PSLₙ(q)

In dimension three we combine the quadratic affine construction, the
Singer subgroup over a prime field, and the semidihedral argument over
the field of three elements. Together with the rank-two and higher
dimensional results this treats the full simple range.
-/

public section
namespace CatLib.HasHowlettIsaacsPrime

open Matrix PSLPrime
open scoped MatrixGroups

universe w

/-- The exceptional field of order three. -/
theorem psl33 {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 3) :
    HasHowlettIsaacsPrime.{w} PSL(3,F) := by
  obtain ⟨div,mp⟩ := psl33_multiplier.{w} hq
  exact ⟨2,Nat.prime_two,div,mp,psl33_index hq⟩

/-- The simple group input for every projective special linear group
of degree three over a finite field. -/
theorem psl3 (F : Type*) [Field F] [Finite F] : HasHowlettIsaacsPrime.{w} PSL(3,F) := by
  by_cases ex : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.card F + 1
  · obtain ⟨p,hp,odd,d⟩ := ex
    exact psl3_of_odd_dvd hp odd d
  rcases exists_three_prime ex with small | ⟨hq,p,hp,cop,ord,lt⟩
  · exact psl33 small
  obtain ⟨d,mp,cp⟩ := singer_criterion.{w} (by decide) hq hp cop ord lt
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,d,mp.central,cp⟩

/-- All degrees at least three, without field-size restrictions. -/
theorem psl_of_three_le (F : Type*) [Field F] [Finite F] {n : ℕ} (hn : 3 ≤ n) :
    HasHowlettIsaacsPrime.{w} PSL(n,F) := by
  rcases hn.eq_or_lt with rfl | lt
  · exact psl3 F
  · exact psl_of_four_le F lt

/-- All projective special linear groups in the simple range. -/
theorem psl (F : Type*) [Field F] [Finite F] {n : ℕ}
    (hn : 3 ≤ n ∨ n = 2 ∧ 4 ≤ Nat.card F) :
    HasHowlettIsaacsPrime.{w} PSL(n,F) := by
  rcases hn with h | ⟨rfl,h⟩
  · exact psl_of_three_le F h
  · exact psl2 F h

/-- The same criterion in Mathlib's arbitrary finite indexing convention. -/
theorem projectiveSpecialLinearGroup (ι F : Type*) [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] (hn : 3 ≤ Nat.card ι ∨ Nat.card ι = 2 ∧ 4 ≤ Nat.card F) :
    HasHowlettIsaacsPrime.{w} (ProjectiveSpecialLinearGroup ι F) := by
  rw [Nat.card_eq_fintype_card] at hn
  let e := Fintype.equivFin ι
  let f : SpecialLinearGroup ι F ≃* SL(Fintype.card ι,F) := {
    toFun A := ⟨reindex e e A.val, (det_reindex_self e A.val).trans A.property⟩
    invFun A := ⟨reindex e.symm e.symm A.val, (det_reindex_self e.symm A.val).trans A.property⟩
    left_inv A := Subtype.ext ((reindex e e).symm_apply_apply A.val)
    right_inv A := Subtype.ext ((reindex e e).apply_symm_apply A.val)
    map_mul' A B := Subtype.ext (map_mul (reindexAlgEquiv F F e) A.val B.val) }
  let g := QuotientGroup.congr _ _ f (Subgroup.map_center_eq f)
  exact of_mulEquiv g (psl F hn)

end CatLib.HasHowlettIsaacsPrime
