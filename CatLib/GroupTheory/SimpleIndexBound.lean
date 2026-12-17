/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:51:55 +08:00
-/
module

public import CatLib.GroupTheory.SolvableIndex
public import CatLib.GroupTheory.CyclicSylowTransfer
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.Nat.Prime.Factorial

/-! # A numerical criterion for the Howlett–Isaacs prime

Lemma 2.2 of R. B. Howlett and I. M. Isaacs, *On groups of central type*.
A proper subgroup of index d in a nonabelian simple group gives a
faithful action by even permutations of d points.
-/

public section
namespace CatLib

open Subgroup

universe w
variable {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]

/-- The action on cosets of a proper subgroup is faithful and factors
through the alternating group. -/
theorem card_dvd_half_factorial_index (nonab : ¬ IsMulCommutative S)
    (J : Subgroup S) (proper : J ≠ ⊤) :
    Nat.card S ∣ J.index.factorial / 2 := by
  classical
  let := Fintype.ofFinite (S ⧸ J)
  have : Nontrivial (S ⧸ J) :=
    Finite.one_lt_card_iff_nontrivial.mp (J.one_lt_index_of_ne_top proper)
  let f := MulAction.toPermHom S (S ⧸ J)
  have inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, ← J.normalCore_eq_ker]
    exact (Normal.eq_bot_or_eq_top _).resolve_right fun e =>
      proper (top_unique (e.ge.trans J.normalCore_le))
  have perf : _root_.commutator S = ⊤ :=
    (Normal.eq_bot_or_eq_top _).resolve_left fun e => nonab ((commutator_eq_bot_iff S).mp e)
  have even (x : S) : f x ∈ alternatingGroup (S ⧸ J) :=
    Abelianization.commutator_subset_ker (Equiv.Perm.sign.comp f)
      (show x ∈ _root_.commutator S by rw [perf]; exact mem_top x)
  let e : S →* alternatingGroup (S ⧸ J) := f.codRestrict _ even
  have hd := card_dvd_of_injective e (fun _ _ eq => inj (congrArg Subtype.val eq))
  rw [nat_card_alternatingGroup] at hd
  exact hd

/-- The Cₚ part of Lemma 2.2. No subgroup of index p can exist,
and larger p-powers cannot divide the group order. -/
theorem SatisfiesCp.of_factorial (nonab : ¬ IsMulCommutative S)
    {p : ℕ} (sq : ¬ p ^ 2 ∣ Nat.card S) (fac : ¬ Nat.card S ∣ p.factorial / 2) :
    SatisfiesCp S p := by
  intro J sol n eq
  have proper : J ≠ ⊤ := by
    rintro rfl
    have solvable : Group.IsSolvable S :=
      Group.isSolvable_of_surjective (f := (Subgroup.topEquiv : _ ≃* S).toMonoidHom)
        Subgroup.topEquiv.surjective
    have lt := Group.isSolvable_iff_commutator_lt.mp solvable ⊤ top_ne_bot
    exact nonab ((commutator_eq_bot_iff S).mp
      ((Normal.eq_bot_or_eq_top _).resolve_right lt.ne))
  have one : n = 1 := by
    have hn : n ≠ 0 := by
      rintro rfl
      exact proper (index_eq_one.mp (by simpa using eq))
    have small : ¬ 2 ≤ n := fun h =>
      sq ((pow_dvd_pow p h).trans (eq ▸ J.index_dvd_card))
    omega
  rw [one, pow_one] at eq
  exact fac (eq ▸ card_dvd_half_factorial_index nonab J proper)

omit [IsSimpleGroup S] in
/-- A Sylow subgroup at a prime occurring at most once is cyclic. -/
theorem SatisfiesMp.of_not_square_dvd {p : ℕ} (prime : p.Prime)
    (sq : ¬ p ^ 2 ∣ Nat.card S) : SatisfiesMp.{w} S p := by
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨P⟩ := Sylow.nonempty (G := S) (p := p)
  have : IsCyclic P := by
    obtain ⟨n, eq⟩ := P.2.exists_card_eq
    have bound : n ≤ 1 := by
      by_contra! hn
      exact sq ((pow_dvd_pow p (show 2 ≤ n from hn)).trans (eq ▸ P.1.card_subgroup_dvd_card))
    apply isCyclic_of_card_dvd_prime (p := p)
    rw [eq]
    simpa using pow_dvd_pow p bound
  exact SatisfiesMp.of_cyclic P

/-- Howlett–Isaacs Lemma 2.2. The factorial test yields both the
multiplier condition and the solvable-index exclusion at this prime. -/
theorem howlettIsaacs_of_factorial (nonab : ¬ IsMulCommutative S)
    {p : ℕ} (prime : p.Prime) (sq : ¬ p ^ 2 ∣ Nat.card S)
    (fac : ¬ Nat.card S ∣ p.factorial / 2) :
    SatisfiesMp.{w} S p ∧ SatisfiesCp S p :=
  ⟨SatisfiesMp.of_not_square_dvd prime sq, SatisfiesCp.of_factorial nonab sq fac⟩

/-- A larger prime divisor rules out the required factorial divisibility. -/
theorem howlettIsaacs_of_larger_prime (nonab : ¬ IsMulCommutative S)
    {p r : ℕ} (prime : p.Prime) (sq : ¬ p ^ 2 ∣ Nat.card S)
    (hr : r.Prime) (dvd : r ∣ Nat.card S) (lt : p < r) :
    SatisfiesMp.{w} S p ∧ SatisfiesCp S p := by
  apply howlettIsaacs_of_factorial nonab prime sq
  intro fac
  exact lt.not_ge (hr.dvd_factorial.mp
    ((dvd.trans fac).trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial (by decide) prime.two_le))))

end CatLib
