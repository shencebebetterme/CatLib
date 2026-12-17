/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:31:58 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.UnitaryPrime
public import CatLib.GroupTheory.UnitaryThreeDegree

/-! # The Howlett–Isaacs prime test for simple unitary groups

In dimension three a solvable subgroup of index prime to q has
index at least q² by the two opposite root groups. This suffices
for the same multiplier and index argument as in higher dimension.
The final theorem accepts any finite indexing type and any nontrivial
involution on the field, with no field-size or parity exceptions.
-/

public section
namespace CatLib.HasHowlettIsaacsPrime

open Matrix Subgroup CatLib.Unitary

universe w
variable {F : Type*} [Field F] [Finite F] [StarRing F] {q n : ℕ}

theorem unitary_three (hq : 3 ≤ q) (card : Nat.card F = q^2)
    (star_pow : ∀ x : F, star x = x^q)
    (N : Subgroup (specialUnitaryGroup (Fin 3) F)) [N.Normal] (cent : N ≤ center _) :
    HasHowlettIsaacsPrime.{w} (specialUnitaryGroup (Fin 3) F ⧸ N) := by
  have base : 2 ≤ q := by omega
  have odd : Odd 3 := by decide
  obtain ⟨p,hp,cop,_,ord⟩ := SymplecticPrime.twice_prime_order base Nat.prime_three odd
    (.inl (by omega))
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨dvd,mp⟩ := unitary_multiplier.{w} base card star_pow (by decide) odd le_rfl
    (by decide) hp cop ord N cent
  refine ⟨p,hp,dvd,mp.central,index_of_degree base card (by decide) odd le_rfl
    (by decide) hp cop ord N (by decide : 3 < 4) ?_⟩
  intro J sol co
  simpa using three_degree hq card star_pow N cent J sol co

variable {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]

/-- Every nonabelian finite simple section isomorphic to a projective
special unitary group of dimension at least three passes the test. -/
theorem of_psu (nonab : ¬ IsMulCommutative S) (nontrivial : ∃ x : F, star x ≠ x)
    (hn : 3 ≤ n) (e : S ≃* ProjectiveSpecialUnitaryGroup (Fin n) F) :
    HasHowlettIsaacsPrime.{w} S := by
  obtain ⟨q,hq,card,frob⟩ := exists_frobenius nontrivial
  by_cases small : q = 2 ∧ n ≤ 5
  · obtain ⟨rfl, h⟩ := small
    exact of_small_unitary nonab card frob hn h e
  apply of_mulEquiv e
  rcases hn.eq_or_lt with rfl | gt
  · exact unitary_three (by omega) card frob _ le_rfl
  · exact unitary_of_four_le hq card frob gt (by omega) _ le_rfl

theorem psu (nontrivial : ∃ x : F, star x ≠ x) (hn : 3 ≤ n)
    [IsSimpleGroup (ProjectiveSpecialUnitaryGroup (Fin n) F)]
    (nonab : ¬ IsMulCommutative (ProjectiveSpecialUnitaryGroup (Fin n) F)) :
    HasHowlettIsaacsPrime.{w} (ProjectiveSpecialUnitaryGroup (Fin n) F) :=
  of_psu nonab nontrivial hn (MulEquiv.refl _)

theorem projectiveSpecialUnitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nontrivial : ∃ x : F, star x ≠ x) (hn : 3 ≤ Nat.card ι)
    [IsSimpleGroup (ProjectiveSpecialUnitaryGroup ι F)]
    (nonab : ¬ IsMulCommutative (ProjectiveSpecialUnitaryGroup ι F)) :
    HasHowlettIsaacsPrime.{w} (ProjectiveSpecialUnitaryGroup ι F) := by
  rw [Nat.card_eq_fintype_card] at hn
  exact of_psu nonab nontrivial hn (projectiveReindex F (Fintype.equivFin ι))

end CatLib.HasHowlettIsaacsPrime
