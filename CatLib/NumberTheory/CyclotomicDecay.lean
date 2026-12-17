/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:26:39 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicLength
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Vanishing of Galois averages at unbounded order -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 800000
variable {N M n m p : ℕ} {x : ℂ}

namespace Sample
variable (A : Sample N)

def avg (x : ℂ) := (∑ i, A.g i x) / A.size

theorem invariant (hx : x ∈ R N) (σ : Aut) : A.avg (σ x) = A.avg x := by
  obtain ⟨π, h⟩ := A.perm σ
  unfold avg
  simp_rw [← fun i => h i x hx]
  rw [Equiv.sum_comp π (fun i => A.g i x)]

theorem agree (B : Sample M) (hx : x ∈ R N) (hy : x ∈ R M) : A.avg x = B.avg x := by
  have h : (B.size : ℂ) * ∑ i, A.g i x = (A.size : ℂ) * ∑ j, B.g j x := by
    have eq (j) : ∑ i, A.g i (B.g j x) = ∑ i, A.g i x := by
      obtain ⟨π, e⟩ := A.perm (B.g j)
      simp_rw [← fun i => e i x hx]
      exact Equiv.sum_comp π (fun i => A.g i x)
    have eq' (i) : ∑ j, B.g j (A.g i x) = ∑ j, B.g j x := by
      obtain ⟨π, e⟩ := B.perm (A.g i)
      simp_rw [← fun j => e j x hy]
      exact Equiv.sum_comp π (fun j => B.g j x)
    calc
      _ = ∑ j, ∑ i, A.g i (B.g j x) := by simp [eq]
      _ = ∑ i, ∑ j, B.g j (A.g i x) := by
        rw [sum_comm]; simp_rw [fun i j => comm A.pos (A.g i) (B.g j) hx]
      _ = _ := by simp [eq']
  rw [avg, avg, div_eq_div_iff (Nat.cast_ne_zero.mpr A.nonempty.ne')
    (Nat.cast_ne_zero.mpr B.nonempty.ne')]
  simpa only [mul_comm] using h

theorem avg_le_one (h : IsOfFinOrder x) : ‖A.avg x‖ ≤ 1 := by
  obtain ⟨k, hk, root⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have unit (i) : ‖A.g i x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, root, map_one] : A.g i x ^ k = 1) hk.ne'
  rw [avg, norm_div, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr A.nonempty)]
  exact (norm_sum_le _ _).trans_eq (by simp [unit])

private theorem prime (hm : 0 < m) (hp : p.Prime) (hx : x ∈ R N)
    (prim : IsPrimitiveRoot x (m * p)) :
    A.avg x = 0 ∨ (¬ p ∣ m ∧ (p - 1 : ℝ) * ‖A.avg x‖ ≤ 1) := by
  have pos := Nat.mul_pos hm hp.pos
  have u : IsPrimitiveRoot (x ^ m) p := prim.pow pos rfl
  have geom : ∀ a : ℕ, ∑ k ∈ range p, A.avg (x ^ (a + m * k)) = 0 := by
    intro a
    have z : ∑ k ∈ range p, (x ^ m) ^ k = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (u.ne_one hp.one_lt))
      rw [geom_sum_mul, u.pow_eq_one, sub_self, zero_mul]
    simp only [avg, ← sum_div]
    rw [sum_comm]
    simp only [← map_sum, pow_add, pow_mul, ← mul_sum, z, mul_zero, map_zero, sum_const_zero, zero_div]
  have fixed (k : ℕ) (cop : (m * p).Coprime k) : A.avg (x ^ k) = A.avg x := by
    obtain ⟨σ, h⟩ := CyclotomicProjection.power_automorphism pos cop
    rw [← h _ prim.pow_eq_one, A.invariant hx]
  by_cases dv : p ∣ m
  · have e (k : ℕ) : A.avg (x ^ (1 + m * k)) = A.avg x := by
      have c : m.Coprime (1 + m * k) := by simp
      exact fixed _ (c.mul_left (c.coprime_dvd_left dv))
    have h := geom 1
    simp only [e, sum_const, card_range, nsmul_eq_mul] at h
    exact .inl ((mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero))
  let a := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr dv) 0 1
  have pa := Nat.modEq_zero_iff_dvd.mp a.property.1
  have eq (k : ℕ) (hk : k ∈ (range p).erase 0) :
      A.avg (x ^ (a.val + m * k)) = A.avg x := by
    obtain ⟨nz, lt⟩ := mem_erase.mp hk
    have c : a.val.Coprime m := Nat.coprime_of_mul_modEq_one 1 (by simpa using a.property.2)
    apply fixed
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
  exact .inr ⟨dv, e.le.trans (A.avg_le_one (prim.isOfFinOrder pos.ne').pow)⟩

theorem decay (r : ℕ) (hx : x ∈ R N) (root : IsOfFinOrder x)
    (outside : x ^ (r + 1).factorial ≠ 1) : (r : ℝ) * ‖A.avg x‖ ≤ 1 := by
  let b := (r + 1).factorial
  have nd : ¬orderOf x ∣ b := fun h => outside (orderOf_dvd_iff_pow_eq_one.mp h)
  by_contra! bad
  apply nd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  rintro p (_ | k) hp dv
  · simp
  rw [pow_succ] at dv
  obtain ⟨l, hl⟩ := dv
  rw [mul_right_comm] at hl
  have pos : 0 < p ^ k * l := Nat.pos_of_mul_pos_right
    (hl ▸ root.orderOf_pos : 0 < p ^ k * l * p)
  rcases A.prime pos hp hx (hl ▸ IsPrimitiveRoot.orderOf x) with z | ⟨notdvd, le⟩
  · norm_num [z] at bad
  have zero : k = 0 := by
    by_contra ne
    exact notdvd (dvd_mul_of_dvd_left (dvd_pow_self _ ne) _)
  subst k
  rw [pow_one]
  apply Nat.dvd_factorial hp.pos
  by_contra! big
  exact bad.not_ge ((mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ p - 1 by
    rw [le_sub_iff_add_le]; exact_mod_cast big.le) (norm_nonneg _)).trans le)

theorem vanish {U : Ultrafilter ℕ} {D : ℕ → ℕ} (S : ∀ i, Sample (D i)) (z : ℕ → ℂ)
    (hz : ∀ i, z i ∈ R (D i)) (root : ∀ i, IsOfFinOrder (z i))
    (moving : ¬ ∃ c, ∀ᶠ i in U, z i = c) :
    Tendsto (fun i => (S i).avg (z i)) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have h : ∀ᶠ i in U, z i ^ (r + 1).factorial ≠ 1 := by
    by_contra bad
    have e : ∀ᶠ i in U, z i ^ (r + 1).factorial = 1 :=
      Ultrafilter.frequently_iff_eventually.mp bad
    let F := Polynomial.nthRootsFinset (r + 1).factorial (1 : ℂ)
    have fin : ∀ᶠ i in U, ∃ c ∈ (F : Set ℂ), z i = c :=
      e.mono fun i hi => ⟨z i, (Polynomial.mem_nthRootsFinset (Nat.factorial_pos _) _).mpr hi, rfl⟩
    obtain ⟨c, _, hc⟩ := (Ultrafilter.eventually_exists_mem_iff F.finite_toSet).mp fin
    exact moving ⟨c, hc⟩
  filter_upwards [h] with i hi
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left (((S i).decay r (hz i) (root i) hi).trans_lt
    ((div_lt_iff₀ he).mp hr)) (Nat.cast_nonneg r)

end Sample
end CatLib.CyclotomicMean
