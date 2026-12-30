/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:00:52 +08:00
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.CharP.Frobenius

/-! # The prime-to-characteristic subgroup

In a finite abelian group the elements of order invertible in the
ground field form the largest subgroup of order invertible in that
field. In characteristic zero this is the whole group.
-/

public section
namespace CatLib
variable {k G : Type*} [Field k] [Group G] [Finite G]

theorem exists_orderOf_eq_char_of_card_eq_zero (h : (Nat.card G : k) = 0) :
    (ringChar k).Prime ∧ ∃ x : G, orderOf x = ringChar k := by
  have d := (CharP.cast_eq_zero_iff k (ringChar k) _).mp h
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · exact ⟨hp, exists_prime_orderOf_dvd_card' (G := G) (ringChar k) (hp := ⟨hp⟩) d⟩
  · rw [hp, zero_dvd_iff] at d
    exact False.elim (Nat.card_pos.ne' d)

section
variable (k A : Type*) [Field k] [CommGroup A]

/-- The prime-to-characteristic torsion subgroup. -/
noncomputable def primeToCharSubgroup : Subgroup A where
  carrier := {x | (orderOf x : k) ≠ 0}
  one_mem' := by simp
  inv_mem' := by
    intro x hx
    change (orderOf x⁻¹ : k) ≠ 0
    rwa [orderOf_inv]
  mul_mem' := by
    intro x y hx hy
    have ne : ((orderOf x * orderOf y : ℕ) : k) ≠ 0 := by
      rw [Nat.cast_mul]
      exact mul_ne_zero hx hy
    have d : orderOf (x * y) ∣ orderOf x * orderOf y := by
      rw [orderOf_dvd_iff_pow_eq_one, mul_pow, pow_mul, pow_orderOf_eq_one, Nat.mul_comm,
        pow_mul, pow_orderOf_eq_one, one_pow, one_pow, one_mul]
    obtain ⟨m,hm⟩ := d
    intro eq
    exact ne (by rw [hm,Nat.cast_mul,eq,zero_mul])

variable {k A}

@[simp] theorem mem_primeToCharSubgroup (x : A) :
    x ∈ primeToCharSubgroup k A ↔ (orderOf x : k) ≠ 0 := Iff.rfl

theorem le_primeToCharSubgroup_iff [Finite A] (H : Subgroup A) :
    H ≤ primeToCharSubgroup k A ↔ (Nat.card H : k) ≠ 0 := by
  constructor
  · intro le z
    obtain ⟨_,x,hx⟩ := exists_orderOf_eq_char_of_card_eq_zero z
    apply (mem_primeToCharSubgroup (k := k) x.val).mp (le x.property)
    simp [hx]
  intro h x hx
  obtain ⟨m,hm⟩ := H.orderOf_dvd_natCard hx
  exact fun z => h (by rw [hm,Nat.cast_mul,z,zero_mul])

@[simp] theorem primeToCharSubgroup_eq_top_iff [Finite A] :
    primeToCharSubgroup k A = ⊤ ↔ (Nat.card A : k) ≠ 0 := by
  rw [← top_le_iff, le_primeToCharSubgroup_iff, Subgroup.card_top]

theorem primeToCharSubgroup_inf_eq [Finite A] (H : Subgroup A) :
    H ⊓ primeToCharSubgroup k A = H ↔ (Nat.card H : k) ≠ 0 :=
  inf_eq_left.trans (le_primeToCharSubgroup_iff H)

/-- The order of the prime-to-characteristic part inside a subgroup,
also covering characteristic zero. -/
theorem card_inf_primeToCharSubgroup (k : Type*) [Field k] (p : ℕ) [CharP k p]
    [Finite A] (H : Subgroup A) :
    Nat.card ↥(H ⊓ primeToCharSubgroup k A) = ordCompl[p] (Nat.card H) := by
  let N := H ⊓ primeToCharSubgroup k A
  have ne : (Nat.card N : k) ≠ 0 := (le_primeToCharSubgroup_iff _).mp inf_le_right
  rcases CharP.char_is_prime_or_zero k p with hp|rfl
  · let : Fact p.Prime := ⟨hp⟩
    let T := N.subgroupOf H
    have hc : Nat.card T = Nat.card N :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show N ≤ H from inf_le_left)).toEquiv
    have hq : IsPGroup p (H ⧸ T) := by
      intro q
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective T q
      refine ⟨(Nat.card H).factorization p, ?_⟩
      rw [← map_pow]
      apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨(x ^ ordProj[p] (Nat.card H)).property, ?_⟩
      have d : orderOf ((x : A) ^ ordProj[p] (Nat.card H)) ∣ ordCompl[p] (Nat.card H) := by
        rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
        exact orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard x.property)
      change (orderOf ((x : A) ^ ordProj[p] (Nat.card H)) : k) ≠ 0
      intro h
      exact Nat.not_dvd_ordCompl hp (Nat.card_pos (α := H)).ne'
        (((CharP.cast_eq_zero_iff k p _).mp h).trans d)
    obtain ⟨n,hn⟩ := hq.exists_card_eq
    rw [← T.index_mul_card, T.index_eq_card, hc, hn,
      Nat.ordCompl_pow_mul_of_not_dvd n hp (mt (CharP.cast_eq_zero_iff k p _).mpr ne)]
  · let := CharP.charP_to_charZero k
    rw [Nat.ordCompl_of_not_prime _ 0 (by decide),
      (primeToCharSubgroup_inf_eq H).mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

end
end CatLib
