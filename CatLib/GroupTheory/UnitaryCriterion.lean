/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:26:43 +08:00
-/
module

public import CatLib.GroupTheory.SLSectionDegree
public import CatLib.GroupTheory.SL2CoprimeDegree
public import CatLib.GroupTheory.UnitaryHyperbolic
public import CatLib.GroupTheory.UnitaryMultiplier

/-! # The Howlett–Isaacs conditions for unitary groups in dimension at least four

Use a hyperbolic subspace of dimension twice the integer part of n/2.
The action of SL on its two complementary isotropic halves gives a
lower bound on the index of a solvable subgroup, while an odd degree
Singer subgroup supplies the cyclic Sylow subgroup. The argument works
also for arbitrary central quotients, without a simplicity hypothesis.
-/

public section
namespace CatLib.Unitary
open Matrix Subgroup
open scoped MatrixGroups

universe w
variable {F : Type*} [Field F] [Finite F] [StarRing F] {q d p n : ℕ}

local notation "SU" => specialUnitaryGroup (Fin n) F

/-- A lower bound on solvable subgroup indices prime to q. -/
theorem hyperbolic_degree (hq : 2 ≤ q) (card : Nat.card F = q^2)
    (star_pow : ∀ x : F, star x = x^q) (hn : 4 ≤ n)
    (N : Subgroup SU) [N.Normal] (cent : N ≤ center SU)
    (J : Subgroup (SU ⧸ N)) (sol : Group.IsSolvable J) (cop : q.Coprime J.index) :
    (q^2)^(n/2-1) ≤ J.index := by
  obtain ⟨f,hf⟩ := exists_hyperbolic hq card star_pow (show 2*(n/2) ≤ n by omega) N cent
  rw [← card]
  rcases (by omega : n/2 = 2 ∨ 3 ≤ n/2) with e | h
  · generalize n/2 = r at f hf e ⊢
    subst r
    rw [show 2-1 = 1 from rfl, pow_one]
    exact SL2Section.solvable_degree_coprime f hf (by rw [card]; nlinarith) J sol
      (by rw [card]; exact cop.pow_left _)
  · exact PSLPrime.solvable_degree h f hf J sol

/-- This form also applies in dimension three, where the degree bound
comes from the unitary root groups instead of a hyperbolic embedding. -/
theorem index_of_degree (hq : 2 ≤ q) (card : Nat.card F = q^2)
    (hd : 3 ≤ d) (odd : Odd d) (lo : d ≤ n) (hi : n < 2*d)
    (hp : p.Prime) (cop : ¬ p ∣ q) (ord : ∀ i : ℕ, p ∣ q^i - 1 ↔ 2*d ∣ i)
    (N : Subgroup SU) [N.Normal] {m : ℕ} (large : d < m)
    (deg : ∀ J : Subgroup (SU ⧸ N), Group.IsSolvable J → q.Coprime J.index →
      (q^2)^(m/2-1) ≤ J.index) : SatisfiesCp (SU ⧸ N) p := by
  intro J sol i eq
  obtain ⟨a,ca,bound⟩ := unitary_order_factor card hd lo hi hp cop ord (order_dvd_gl N)
  have div := J.index_dvd_card.trans bound
  rw [eq] at div
  have limit := unitary_small_part hq hd odd large hp ord
    (((hp.coprime_iff_not_dvd.mpr ca).pow_left i).dvd_of_dvd_mul_left div)
  have lower := deg J sol (by rw [eq]; exact (hp.coprime_iff_not_dvd.mpr cop).symm.pow_right i)
  exact limit.not_ge (eq ▸ lower)

theorem central_quotient (hq : 2 ≤ q) (card : Nat.card F = q^2)
    (star_pow : ∀ x : F, star x = x^q) (hn : 4 ≤ n) (exc : 2 < q ∨ 6 ≤ n)
    (N : Subgroup SU) [N.Normal] (cent : N ≤ center SU) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (SU ⧸ N) ∧
      SatisfiesMp.{w} (SU ⧸ N) p ∧ SatisfiesCp (SU ⧸ N) p := by
  obtain ⟨d,p,hd,odd,lo,hi,hp,cop,_,ord⟩ := choose_unitary_degree hn hq exc
  obtain ⟨hit,mp⟩ := unitary_multiplier.{w} hq card star_pow hd odd lo.le hi hp cop ord N cent
  exact ⟨p,hp,hit,mp,index_of_degree hq card hd odd lo.le hi hp cop ord N lo
    (hyperbolic_degree hq card star_pow hn N cent)⟩

end CatLib.Unitary
