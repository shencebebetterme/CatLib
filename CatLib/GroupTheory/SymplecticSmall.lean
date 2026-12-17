/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:08:21 +08:00
-/
module

public import CatLib.GroupTheory.SymplecticBinary

/-! # Small binary ranks in the symplectic prime test

In ranks three and four use the primes five and seven respectively.
The chosen prime occurs only once in the group order. A full-rank
SL₂ section rules out a solvable subgroup of index equal to that prime.
-/

public section
namespace CatLib.SymplecticPrime

open Subgroup Matrix
open scoped MatrixGroups

universe w

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]
    (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (cent : N ≤ center (symplecticGroup ι F))

include cent

private theorem binary_index {p : ℕ} (hp : p.Prime) (hq : Nat.card F = 2)
    (hn : 0 < Nat.card ι) (size : 4 ≤ 2 ^ Nat.card ι) (le : p ≤ 2 ^ Nat.card ι - 1)
    (sq : ¬ p^2 ∣ Nat.card (symplecticGroup ι F ⧸ N)) :
    SatisfiesCp (symplecticGroup ι F ⧸ N) p := by
  obtain ⟨E,_,_,card,f,ker⟩ := extension_section N cent hn le_rfl
  rw [hq] at card
  apply SL2Section.index_excluded f ker (card.symm ▸ size) hp sq
  have d := SL2Section.split_card_dvd E
  rw [card] at d
  have two : 2 ∣ 2 ^ Nat.card ι := dvd_pow_self _ hn.ne'
  have cop : (2 ^ Nat.card ι - 1).Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  exact le.trans (Nat.le_of_dvd Nat.card_pos (cop.dvd_of_dvd_mul_left d))

theorem binary_three (hn : Nat.card ι = 3) (hq : Nat.card F = 2) :
    5 ∣ Nat.card (symplecticGroup ι F ⧸ N) ∧ SatisfiesMp.{w} (symplecticGroup ι F ⧸ N) 5 ∧
      SatisfiesCp (symplecticGroup ι F ⧸ N) 5 := by
  obtain ⟨E,_,_,card,f,ker⟩ := extension_section N cent (by decide : 0 < 2) (by omega)
  have sq : ¬ 5^2 ∣ Nat.card (symplecticGroup ι F ⧸ N) := by
    intro bad
    let := Fintype.ofFinite F
    have h := bad.trans (order_dvd N)
    rw [hn, card_GL_field, ← Nat.card_eq_fintype_card, hq] at h
    exact absurd h (by decide)
  have hp : Nat.Prime 5 := by decide
  refine ⟨SL2Section.prime_dvd f ker hp (by decide) ?_,
    SatisfiesMp.of_not_square_dvd hp sq,
    binary_index N cent hp hq (by omega) (by rw [hn]; decide) (by rw [hn]; decide) sq⟩
  rw [PSL2Prime.card_sl_two, card, hq]
  decide

theorem binary_four (hn : Nat.card ι = 4) (hq : Nat.card F = 2) :
    7 ∣ Nat.card (symplecticGroup ι F ⧸ N) ∧ SatisfiesMp.{w} (symplecticGroup ι F ⧸ N) 7 ∧
      SatisfiesCp (symplecticGroup ι F ⧸ N) 7 := by
  obtain ⟨E,_,_,card,f,ker⟩ := extension_section N cent (by decide : 0 < 3) (by omega)
  have sq := seven_square N hn hq
  have hp : Nat.Prime 7 := by decide
  refine ⟨SL2Section.prime_dvd f ker hp (by decide) ?_,
    SatisfiesMp.of_not_square_dvd hp sq,
    binary_index N cent hp hq (by omega) (by rw [hn]; decide) (by rw [hn]; decide) sq⟩
  rw [PSL2Prime.card_sl_two, card, hq]
  decide

end CatLib.SymplecticPrime
