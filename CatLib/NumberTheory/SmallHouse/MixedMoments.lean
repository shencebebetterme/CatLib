/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:02:47 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Alignment

/-! # Mixed moments of two distinct frequency pairs -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {p : ℕ} {u v a b : ℂ}

structure Modes (p : ℕ) (u v : ℂ) : Prop where
  prime : p.Prime
  large : 11 ≤ p
  left : IsPrimitiveRoot u p
  right : IsPrimitiveRoot v p
  diff : u ≠ v
  prod : u*v ≠ 1

namespace Modes
variable (h : Modes p u v)
include h

theorem flip : Modes p v u :=
  ⟨h.prime,h.large,h.right,h.left,h.diff.symm,by rw [mul_comm]; exact h.prod⟩

theorem norm : ‖u‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one h.left.pow_eq_one h.prime.ne_zero

theorem orthogonal (a b : ℂ) :
    ∑ k ∈ range p, tone u a k * tone v b k = 0 := by
  rw [inner h.prime.pos h.left.pow_eq_one h.right.pow_eq_one,ite_eq_right h.prod,
    ite_eq_right h.diff,zero_add]

theorem double : Modes p (u^2) (v^2) := by
  have big := h.large
  have cop := (h.prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))).symm
  refine ⟨h.prime,big,h.left.pow_of_coprime _ cop,h.right.pow_of_coprime _ cop,?_,?_⟩
  · have nv := h.right.ne_zero h.prime.ne_zero
    have prim := isPrimitiveRoot_of_mem_nthRootsFinset h.prime ((mem_nthRootsFinset h.prime.pos _).mpr
      (show (u/v)^p = 1 by rw [div_pow,h.left.pow_eq_one,h.right.pow_eq_one,div_one]))
      (fun e => h.diff ((div_eq_one_iff_eq nv).mp e))
    intro e
    apply prim.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega)
    rw [div_pow,e,div_self (pow_ne_zero _ nv)]
  · have prim := isPrimitiveRoot_of_mem_nthRootsFinset h.prime ((mem_nthRootsFinset h.prime.pos _).mpr
      (show (u*v)^p = 1 by rw [mul_pow,h.left.pow_eq_one,h.right.pow_eq_one,mul_one])) h.prod
    rw [← mul_pow]
    exact prim.pow_ne_one_of_pos_of_lt (by decide) (by omega)

theorem mix22 (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∑ k ∈ range p, tone u a k ^2 * tone v b k ^2 = 4*p := by
  have f (k) : tone u a k ^2 * tone v b k ^2 =
      tone (u^2) (a^2) k * tone (v^2) (b^2) k +
      2*tone (u^2) (a^2) k + 2*tone (v^2) (b^2) k + 4 := by
    rw [tone_square h.norm ha,tone_square h.flip.norm hb]
    ring
  simp only [f,sum_add_distrib,← mul_sum,h.double.orthogonal,tone_sum h.double.left.pow_eq_one,
    tone_sum h.double.right.pow_eq_one,ite_eq_right (h.double.left.ne_one h.prime.one_lt),
    ite_eq_right (h.double.right.ne_one h.prime.one_lt),sum_const,card_range,nsmul_eq_mul]
  ring

def Cross (u v : ℂ) : Prop := u^3*v = 1 ∨ u^3 = v

theorem exclusive (l : Cross u v) : ¬ Cross v u := by
  have big := h.large
  have eight := h.left.pow_ne_one_of_pos_of_lt (by decide : 8 ≠ 0) (by omega)
  have ten := h.left.pow_ne_one_of_pos_of_lt (by decide : 10 ≠ 0) (by omega)
  have un := h.left.ne_zero h.prime.ne_zero
  rintro (r|r) <;> rcases l with l|l
  · apply eight
    calc
      u^8 = u^8*(v^3*u) := by rw [r,mul_one]
      _ = (u^3*v)^3 := by ring
      _ = 1 := by rw [l,one_pow]
  · apply ten
    rw [← l] at r
    exact (show u^10 = (u^3)^3*u by ring).trans r
  · apply ten
    calc
      u^10 = u^9*v^3 := by rw [r]; ring
      _ = (u^3*v)^3 := by ring
      _ = 1 := by rw [l,one_pow]
  · apply eight
    apply mul_right_cancel₀ un
    rw [one_mul,← pow_succ,show 8+1 = 3*3 by decide,pow_mul,l,r]

theorem mix31 (ha : ‖a‖ = 1) (b : ℂ) :
    ∑ k ∈ range p, tone u a k ^3 * tone v b k =
      (if u^3*v = 1 then p*(2*(a^3*b).re) else 0) +
      (if u^3 = v then p*(2*(a^3*conj b).re) else 0) := by
  have root : (u^3)^p = 1 := by rw [pow_right_comm,h.left.pow_eq_one,one_pow]
  simp_rw [tone_cube h.norm ha,add_mul,mul_assoc (3:ℝ)]
  rw [sum_add_distrib,← mul_sum,h.orthogonal,mul_zero,add_zero,
    inner h.prime.pos root h.right.pow_eq_one]

theorem corr (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {t : ℝ}
    (case' : t = 2 ∨ t = 1 ∧ (37/10 ≤ |2*a.re + 2*b.re| ∨
      (2*a.re)^2 = 3 ∧ (2*b.re)^2 = 3)) :
    -(p:ℝ)*t ≤ ∑ k ∈ range p, tone u a k ^3 * tone v b k := by
  have big := h.large
  rw [h.mix31 ha]
  split
  · rename_i l
    have ne : u^3 ≠ v := by
      intro e
      apply h.left.pow_ne_one_of_pos_of_lt (by decide : 6 ≠ 0) (by omega)
      rw [← e] at l
      exact (show u^6 = u^3*u^3 by ring).trans l
    rw [ite_eq_right ne,add_zero,neg_mul,← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using corr_bound ha (b := conj b) (by simp [hb]) (t := t) (by simpa using case')
  rw [zero_add]
  split
  · rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left (corr_bound ha hb case') (by positivity)
  · rcases case' with rfl|⟨rfl,_⟩ <;> simp

theorem zero_corr (ha : ‖a‖ = 1) (b : ℂ) (ne : ¬ Cross u v) :
    ∑ k ∈ range p, tone u a k ^3 * tone v b k = 0 := by
  rw [h.mix31 ha,ite_eq_right (fun e => ne (.inl e)),ite_eq_right (fun e => ne (.inr e)),zero_add]

end Modes

end CatLib.CyclotomicMean.Harmonic
