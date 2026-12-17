/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:11:11 +08:00
-/
module

public import CatLib.GroupTheory.AffineFixed
public import CatLib.GroupTheory.SymplecticPrime
import CatLib.GroupTheory.SolvableRadical
import CatLib.GroupTheory.PSL2Arithmetic

/-! # Fourth-order primes in rank two

An odd divisor p of q²+1 has multiplicative order four for the residue q.
The SL₂ section over the quadratic extension detects the multiplier.
In odd characteristic the sharper affine estimate rules out a
solvable subgroup of p-power index.
-/

public section
namespace CatLib.SymplecticPrime

open Matrix Subgroup PSL2Prime
open scoped MatrixGroups

universe w
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]

/-- An odd prime divisor exists even when q is odd, since q²+1 is
never divisible by four. -/
theorem fourth_prime {q : ℕ} (hq : 2 ≤ q) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ q^2 + 1 := by
  rcases odd_prime_or_two_power (Nat.succ_ne_zero (q^2)) with h | ⟨e,he⟩
  · exact h
  have ge : 2 ≤ e := by
    by_contra! sm
    interval_cases e <;> nlinarith
  have d : 4 ∣ q^2 + 1 := by rw [show q^2 + 1 = 2^e from he]; exact pow_dvd_pow 2 ge
  rcases Nat.even_or_odd q with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rw [show (t+t)^2 = 4*t^2 by ring] at d
    omega
  · rw [show (2*t+1)^2 = 4*(t^2+t)+1 by ring] at d
    omega

/-- The sole p-part in the general linear group order comes from q²+1. -/
theorem fourth_bound (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (hn : Nat.card ι = 2) {p : ℕ} (hp : p.Prime) (nt : p ≠ 2)
    (dvd : p ∣ Nat.card F ^ 2 + 1) :
    ∃ m : ℕ, ¬ p ∣ m ∧ Nat.card (symplecticGroup ι F ⧸ N) ∣ m * (Nat.card F ^ 2 + 1) := by
  let q := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  have nd := PSL2Prime.nonsplit_coprime (one_le_pow₀ (show 1 ≤ q by omega)) hp nt dvd
  have np : ¬ p ∣ q := fun h => nd (dvd_mul_of_dvd_left (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
  have low : ¬ p ∣ q^2 - 1 := fun h => nd (dvd_mul_of_dvd_right h _)
  have : Fact p.Prime := ⟨hp⟩
  have ord : ∀ i : ℕ, p ∣ q^i - 1 ↔ 4 ∣ i := by
    have iff (i : ℕ) : p ∣ q^i - 1 ↔ (q : ZMod p)^i = 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ q)),
        Nat.cast_one, Nat.cast_pow, sub_eq_zero]
    have eq : orderOf (q : ZMod p) = 4 := by
      apply orderOf_eq_prime_pow (p := 2) (n := 1)
      · exact mt (iff 2).mpr low
      · apply (iff 4).mp
        rw [show q^4 = (q^2)^2 by ring,
          show (q^2)^2 - 1 = (q^2+1)*(q^2-1) by simpa using Nat.sq_sub_sq (q^2) 1]
        exact dvd_mul_of_dvd_left dvd _
    intro i
    rw [iff, ← orderOf_dvd_iff_pow_eq_one,eq]
  obtain ⟨m,hm,eq⟩ := PSLPrime.gl_order_factor (n := 4) (by decide) le_rfl (by decide) hp np ord
  have bound := order_dvd N
  rw [hn] at bound
  change Nat.card (GL (Fin 4) F) = m * (q^4-1) at eq
  rw [show q^4 = (q^2)^2 by ring,
    show (q^2)^2 - 1 = (q^2-1)*(q^2+1) by rw [mul_comm]; simpa using Nat.sq_sub_sq (q^2) 1,
    ← mul_assoc] at eq
  exact ⟨_,hp.not_dvd_mul hm low,bound.trans eq.dvd⟩

/-- In odd characteristic, even the equality case of the affine
degree bound is excluded by a fixed point of the translations. -/
theorem odd_index {E S : Type*} [Field E] [Finite E] [Group S] [Finite S]
    (f : SL(2,E) →* S) (cent : f.ker ≤ center SL(2,E))
    (hE : 4 ≤ Nat.card E) (odd : Odd (Nat.card E)) {p m : ℕ}
    (hp : p.Prime) (nt : p ≠ 2) (cop : ¬ p ∣ m)
    (bound : Nat.card S ∣ m * (Nat.card E + 1)) : SatisfiesCp S p := by
  intro J sol i eq
  have d := J.index_dvd_card.trans bound
  rw [eq] at d
  have div := ((hp.coprime_iff_not_dvd.mpr cop).pow_left i).dvd_of_dvd_mul_left d
  have two : 2 ∣ Nat.card E + 1 := by obtain ⟨k,hk⟩ := odd; omega
  have np := hp.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ 2 from fun h => nt ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))
  have high := Nat.le_of_dvd (Nat.succ_pos _) ((np.pow_left i).mul_dvd_of_dvd_of_dvd div two)
  have : Group.IsSolvable f.ker :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective cent)
  let K := J.comap f
  have : Group.IsSolvable K := solvable_comap f J
  let π := QuotientGroup.mk' (center SL(2,E))
  have proper := proper_of_solvable hE (K.map π)
    (Group.isSolvable_of_surjective (π.subgroupMap_surjective K))
  have small := split_order_lt_index hE _ proper
  have le : (K.map π).index ≤ K.index :=
    Nat.le_of_dvd Nat.card_pos (K.index_map_dvd (QuotientGroup.mk'_surjective _))
  have le' : K.index ≤ J.index := by
    rw [show K = J.comap f from rfl, index_comap, ← J.relIndex_top_right]
    exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact index_ne_zero_of_finite)
  have lo := Nat.le_of_dvd (Nat.mul_pos (by decide) Nat.card_pos) (SL2Section.split_card_dvd E)
  have same : (K.map π).index = p^i := by omega
  have rel : (Nat.card E).Coprime (K.map π).index := by
    rw [same]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right div
  have := split_order_succ_lt_index hE _ proper rel
  omega

/-- Rank two over fields of odd order. -/
theorem odd_two (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (cent : N ≤ center (symplecticGroup ι F))
    (hn : Nat.card ι = 2) (odd : Odd (Nat.card F)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (symplecticGroup ι F ⧸ N) ∧
      SatisfiesMp.{w} (symplecticGroup ι F ⧸ N) p ∧ SatisfiesCp (symplecticGroup ι F ⧸ N) p := by
  have low : 2 ≤ Nat.card F := Finite.one_lt_card
  obtain ⟨p,hp,nt,d⟩ := fourth_prime low
  obtain ⟨m,cop,bound⟩ := fourth_bound N hn hp nt d
  obtain ⟨E,_,_,size,f,ker⟩ := extension_section N cent (by decide : 0 < 2) hn.ge
  rw [← size] at d bound
  obtain ⟨div,mp⟩ := SL2Section.multiplier.{w} f ker hp nt cop d bound
  exact ⟨p,hp,div,mp,odd_index f ker (by rw [size]; nlinarith) (size.symm ▸ odd.pow)
    hp nt cop bound⟩

end CatLib.SymplecticPrime
