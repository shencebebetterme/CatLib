/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:53:40 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.Stabilizer

/-! # A uniform bound for conditional root-of-unity averages -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 850000
variable {N M : ℕ} {x z : ℂ}
set_option backward.isDefEq.respectTransparency false
namespace Sample
variable (A : Sample N)

private theorem layer_bound {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hx : x ∈ R N)
    (hz : z ∈ R N) (unit : z^M = 1) (dvM : M ∣ m) (xp : x ^ (m*p) = 1)
    (neq : x ^ m ≠ 1) :
    A.conditional z x = 0 ∨ (¬ p ∣ m ∧ (p - 1 : ℝ) * ‖A.conditional z x‖ ≤ 1) := by
  have pos := Nat.mul_pos hm hp.pos
  have root := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,pos,xp⟩
  have geom : ∀ a : ℕ, ∑ k ∈ range p, A.conditional z (x ^ (a + m * k)) = 0 := by
    intro a
    have geo : ∑ k ∈ range p, (x ^ m) ^ k = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr neq)
      rw [geom_sum_mul, ← pow_mul,xp, sub_self, zero_mul]
    simp only [conditional, ← sum_div]
    rw [sum_comm]
    simp only [← map_sum, pow_add, pow_mul, ← mul_sum, geo, mul_zero, map_zero, sum_const_zero, zero_div]
  have fixed (k : ℕ) (con : k ≡ 1 [MOD m]) (cop : (m * p).Coprime k) : A.conditional z (x ^ k) = A.conditional z x := by
    obtain ⟨σ, h⟩ := CyclotomicProjection.power_automorphism pos cop
    have fix : σ z = z := by
      have pow : z^m = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one unit).trans dvM)
      rw [h z (by rw [pow_mul,pow,one_pow]),pow_eq_pow_of_modEq con pow,pow_one]
    rw [← h x xp, A.invariant_of_fixing hz hx fix]
  by_cases dv : p ∣ m
  · have e (k : ℕ) : A.conditional z (x ^ (1 + m * k)) = A.conditional z x := by
      have c : m.Coprime (1 + m * k) := by simp
      exact fixed _ (by simp [Nat.ModEq]) (c.mul_left (c.coprime_dvd_left dv))
    have h := geom 1
    simp only [e, sum_const, card_range, nsmul_eq_mul] at h
    exact .inl ((mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero))
  let a := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr dv) 0 1
  have pa := Nat.modEq_zero_iff_dvd.mp a.property.1
  have eq (k : ℕ) (hk : k ∈ (range p).erase 0) :
      A.conditional z (x ^ (a.val + m * k)) = A.conditional z x := by
    obtain ⟨nz, lt⟩ := mem_erase.mp hk
    have c : a.val.Coprime m := Nat.coprime_of_mul_modEq_one 1 (by simpa using a.property.2)
    apply fixed
    · simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using a.property.2
    apply Nat.Coprime.mul_left
    · simpa using c.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro bad
    exact (hp.dvd_mul.mp ((Nat.dvd_add_right pa).mp bad)).elim dv
      (fun d => (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d).not_gt (mem_range.mp lt))
  have h := geom a.val
  rw [← sum_erase_add _ _ (mem_range.mpr hp.pos), sum_congr rfl eq, sum_const,
    card_erase_of_mem (mem_range.mpr hp.pos), card_range, nsmul_eq_mul] at h
  have e := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_mul, Complex.norm_natCast, Nat.cast_sub hp.pos, Nat.cast_one, norm_neg] at e
  exact .inr ⟨dv, e.le.trans (A.conditional_le_one hz root.pow)⟩

/-- Fix all roots of order dividing M. For any other root, averaging
over the remaining automorphisms costs at most the reciprocal of r. -/
theorem relative_decay (r : ℕ) (hm : 0 < M) (small : ∀ p : ℕ, p.Prime → p ≤ r → p ∣ M)
    (hz : z ∈ R N) (unit : z^M = 1) (hx : x ∈ R N) (root : IsOfFinOrder x)
    (outside : x^M ≠ 1) : (r : ℝ) * ‖A.conditional z x‖ ≤ 1 := by
  have pos := (root.pow (n := M)).orderOf_pos
  obtain ⟨p,hp,l,e⟩ := Nat.exists_prime_and_dvd
    (show orderOf (x^M) ≠ 1 from mt orderOf_eq_one_iff.mp outside)
  rw [mul_comm] at e
  rw [e] at pos
  have hl := Nat.pos_of_mul_pos_right pos
  have eq : x ^ (M*l*p) = 1 := by rw [mul_assoc,pow_mul,← e,pow_orderOf_eq_one]
  have ne : x ^ (M*l) ≠ 1 := by
    rw [pow_mul]
    exact pow_ne_one_of_lt_orderOf hl.ne' (by rw [e]; exact lt_mul_of_one_lt_right hl hp.one_lt)
  rcases A.layer_bound (Nat.mul_pos hm hl) hp hx hz unit (dvd_mul_right _ _) eq ne with h|⟨nd,le⟩
  · simp [h]
  have big : r < p := lt_of_not_ge fun b => nd (dvd_mul_of_dvd_left (small p hp b) _)
  exact (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ p-1 by
    rw [le_sub_iff_add_le]; exact_mod_cast big) (norm_nonneg _)).trans le

end Sample
end CatLib.CyclotomicMean
