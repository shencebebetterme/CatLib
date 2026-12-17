/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:30:01 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryCriterion
public import CatLib.GroupTheory.UnitaryFourOrder
public import CatLib.GroupTheory.UnitaryInvolution
public import CatLib.GroupTheory.TwoPrimeSolvable
public import CatLib.RepresentationTheory.Projective.SimpleGroupPrimes
public import CatLib.RepresentationTheory.Projective.PSL2Prime
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # The multiplier and solvable index conditions for special unitary groups

The generic argument needs no simplicity assumption. In dimensions
four and five over the field of order four the odd-degree construction
has an exceptional exponent, so we apply Howlett–Isaacs Lemma 2.2 to
the exact orders obtained by counting orthonormal frames.
-/

@[expose] public section
namespace CatLib
open Subgroup Matrix

universe w
variable {F : Type*} [Field F] [StarRing F]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Unitary

theorem reindex_mem (e : ι ≃ κ) (A : specialUnitaryGroup ι F) :
    reindex e e A.val ∈ specialUnitaryGroup κ F := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, det_reindex_self]
  have eq := (mem_specialUnitaryGroup_iff.mp A.property)
  refine ⟨?_, eq.2⟩
  have h := congrArg (reindexAlgEquiv F F e) (mem_unitaryGroup_iff.mp eq.1)
  rw [map_mul, map_one] at h
  exact h

/-- Reindex a projective special unitary group by any equivalence. -/
noncomputable def projectiveReindex (F : Type*) [Field F] [StarRing F] (e : ι ≃ κ) :
    ProjectiveSpecialUnitaryGroup ι F ≃* ProjectiveSpecialUnitaryGroup κ F :=
  let f : specialUnitaryGroup ι F ≃* specialUnitaryGroup κ F :=
    { toFun A := ⟨reindex e e A.val, reindex_mem e A⟩
      invFun A := ⟨reindex e.symm e.symm A.val, reindex_mem e.symm A⟩
      left_inv A := Subtype.ext ((reindex e e).symm_apply_apply A.val)
      right_inv A := Subtype.ext ((reindex e e).apply_symm_apply A.val)
      map_mul' A B := Subtype.ext (map_mul (reindexAlgEquiv F F e) A.val B.val) }
  QuotientGroup.congr _ _ f (Subgroup.map_center_eq f)

end Unitary

namespace HasHowlettIsaacsPrime
open CatLib.Unitary

variable [Finite F] {q n : ℕ}

/-- The general central quotient test, away from two small binary cases. -/
theorem unitary_of_four_le (hq : 2 ≤ q) (card : Nat.card F = q^2)
    (star_pow : ∀ x : F, star x = x^q) (hn : 4 ≤ n) (exc : 2 < q ∨ 6 ≤ n)
    (N : Subgroup (specialUnitaryGroup (Fin n) F)) [N.Normal] (cent : N ≤ center _) :
    HasHowlettIsaacsPrime.{w} (specialUnitaryGroup (Fin n) F ⧸ N) := by
  obtain ⟨p,hp,hit,mp,cp⟩ := Unitary.central_quotient.{w} hq card star_pow hn exc N cent
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,hit,mp.central,cp⟩

/-- Arbitrary nontrivial finite-field involution in dimensions ≥ 6. -/
theorem psu_of_six_le (nontrivial : ∃ x : F, star x ≠ x) (hn : 6 ≤ n) :
    HasHowlettIsaacsPrime.{w} (ProjectiveSpecialUnitaryGroup (Fin n) F) := by
  obtain ⟨q,hq,card,frob⟩ := exists_frobenius nontrivial
  exact unitary_of_four_le hq card frob (by omega) (.inr hn) _ le_rfl

variable {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]

/-- The three low dimensions over the field of order four. At n = 3
Burnside's two-prime theorem excludes a nonabelian simple group. -/
theorem of_small_unitary (nonab : ¬ IsMulCommutative S)
    (card : Nat.card F = 4) (star_pow : ∀ x : F, star x = x^2)
    (hn : 3 ≤ n) (small : n ≤ 5)
    (e : S ≃* ProjectiveSpecialUnitaryGroup (Fin n) F) : HasHowlettIsaacsPrime.{w} S := by
  have size := Nat.card_congr e.toEquiv
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl
  · have dvd : Nat.card S ∣ 2^3 * 3^4 := by
      rw [size]
      refine (card_quotient_dvd_card _).trans ?_
      rw [show 2^3 * 3^4 = fourUnitaryOrder 3 from rfl,
        ← card_special_four card star_pow (by decide : 0 < 3)]
      exact dvd_mul_right _ _
    exact (nonab (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr
      (FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers
        Nat.prime_two Nat.prime_three S dvd)))).elim
  · have order := size.trans (card_psu_four_two card star_pow)
    exact of_factorial nonab (by decide : Nat.Prime 5) (by rw [order]; decide)
      (by rw [order]; decide) (by rw [order]; decide)
  · have order := size.trans (card_psu_five_two card star_pow)
    exact of_factorial nonab (by decide : Nat.Prime 11) (by rw [order]; decide)
      (by rw [order]; decide) (by rw [order]; decide)

end HasHowlettIsaacsPrime
end CatLib
