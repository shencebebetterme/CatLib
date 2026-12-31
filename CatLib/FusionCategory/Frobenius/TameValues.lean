/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:22:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformizerPowers
public import CatLib.FusionCategory.Frobenius.PointPowers

/-! # Separation of exponents at a tame parameter -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

variable {E : Type} [Field E] {V : ValuationSubring E} {t : E} {p m : ℕ}

/-- A nonzero element has integral order after scaling by m. -/
def Value (V : ValuationSubring E) (t : E) (m : ℕ) (a : E) : Prop :=
  a ≠ 0 → ∃ d : ℤ, V.valuation a ^ m = V.valuation t ^ d

structure Parameter (V : ValuationSubring E) (t : E) : Prop where
  ne : t ≠ 0
  small : V.valuation t < 1

theorem Parameter.pos (h : Parameter V t) : 0 < V.valuation t :=
  V.valuation.pos_iff.mpr h.ne

theorem Parameter.mem (h : Parameter V t) : t ∈ V := (V.valuation_le_one_iff _).mp h.small.le

theorem Parameter.unique (h : Parameter V t) (cop : p.Coprime m) {i j : Fin p} {a b : E}
    (va : Value V t m a) (vb : Value V t m b)
    (ha : a ^ p * t ^ i.val ≠ 0) (hb : b ^ p * t ^ j.val ≠ 0)
    (eq : V.valuation (a ^ p * t ^ i.val) = V.valuation (b ^ p * t ^ j.val)) :
    i = j := by
  have pos : p ≠ 0 := (Nat.zero_lt_of_lt i.isLt).ne'
  obtain ⟨u,s⟩ := va (fun e => ha (by rw [e,zero_pow pos,zero_mul]))
  obtain ⟨v,r⟩ := vb (fun e => hb (by rw [e,zero_pow pos,zero_mul]))
  have w := congrArg (· ^ m) eq
  rw [map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,mul_pow,mul_pow,← pow_mul,
    mul_comm p m,pow_mul,s,← pow_mul (V.valuation b),mul_comm p m,pow_mul,r] at w
  have same : u*p + i.val * (m:ℤ) = v*p + j.val * (m:ℤ) := by
    apply (zpow_right_strictAnti₀ h.pos h.small).injective
    simp only [zpow_add₀ h.pos.ne',zpow_mul,zpow_natCast]
    exact w
  have dvd : (p:ℤ) ∣ (i.val:ℤ) - j.val := by
    apply cop.isCoprime.dvd_of_dvd_mul_left
    exact ⟨v-u,by linear_combination same⟩
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)
  exact Fin.ext (by omega)

theorem term {J : Type} [Fintype J] (f : J → E)
    (sep : ∀ i j, f i ≠ 0 → f j ≠ 0 → V.valuation (f i) = V.valuation (f j) → i = j)
    (ok : ∑ i, f i ∈ V) (j) : f j ∈ V := by
  obtain ⟨a,ha,h⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (f i))
    ⟨j,Finset.mem_univ _⟩
  by_cases n : f a = 0
  · have e := h j (Finset.mem_univ _)
    rw [n,map_zero] at e
    exact (V.valuation_le_one_iff _).mp (e.trans zero_le)
  have t := (V.valuation_le_one_iff _).mpr ok
  rw [V.valuation.map_sum_eq_of_lt ha] at t
  · exact (V.valuation_le_one_iff _).mp ((h j (Finset.mem_univ _)).trans t)
  intro i hi
  by_cases m : f i = 0
  · rw [m,map_zero]
    exact V.valuation.pos_iff.mpr n
  exact (h i (Finset.mem_univ _)).lt_of_ne fun e =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr (sep i a m n e))

def scale (t : E) (m p : ℕ) := if m = 1 then (1:E) else t^p

theorem Parameter.bound (h : Parameter V t) (cop : p.Coprime m)
    (a : Fin p → E) (grid : ∀ i, Value V t m (a i))
    (ok : ∑ i, a i ^ p * t ^ i.val ∈ V) (i : Fin p) :
    scale t m p * (a i)^p ∈ V := by
  have u := term (fun j : Fin p => a j ^ p * t ^ j.val)
    (fun i j => h.unique (i := i) (j := j) cop (grid i) (grid j)) ok i
  unfold scale
  split_ifs with e
  · subst m
    rw [one_mul]
    by_cases nz : a i = 0
    · rw [nz,zero_pow (Nat.zero_lt_of_lt i.isLt).ne']
      exact V.zero_mem
    obtain ⟨v,r⟩ := grid i nz
    rw [pow_one] at r
    have le := (V.valuation_le_one_iff _).mpr u
    rw [map_mul,map_pow,map_pow,r,← zpow_natCast (V.valuation t ^ v),
      ← zpow_mul,← zpow_natCast _ i.val,← zpow_add₀ h.pos.ne',
      zpow_le_one_iff_right_of_lt_one₀ h.pos h.small] at le
    refine V.pow_mem ((V.valuation_le_one_iff _).mp ?_) _
    rw [r,zpow_le_one_iff_right_of_lt_one₀ h.pos h.small]
    by_contra! k
    have l := mul_le_mul_of_nonneg_right (show v ≤ -1 by omega) (Int.natCast_nonneg p)
    rw [neg_one_mul] at l
    omega
  have v := V.toSubring.mul_mem (V.pow_mem h.mem (p-i.val)) u
  rwa [mul_left_comm,← pow_add,Nat.sub_add_cancel i.isLt.le,mul_comm] at v

end Axis

end CatLib.Frobenius.External.Companion.Specialization
