/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:38:19 +08:00
-/
module

public import Mathlib.RingTheory.WittVector.Teichmuller
public import CatLib.NumberTheory.CodegreeNorm

/-! # Propagation of divisibility for power traces

The power sums at successive powers of a prime are the ghost components
of a sum of Teichmüller lifts. If the first `n` such sums vanish modulo
`p^n`, so does the next one. This transfers vanishing of indicator sums
down through one prime factor at a time.
-/

@[expose] public section
noncomputable section

namespace CatLib.WittTrace
open WittVector Finset
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
private theorem tail (x : WittVector p R) (n : ℕ)
    (h : ∀ i < n, (p : R) ∣ x.coeff i) :
    (p : R) ^ (n + 1) ∣ ghostComponent n x - (p : R) ^ n * x.coeff n := by
  rw [ghostComponent_apply,aeval_wittPolynomial,sum_range_succ,Nat.sub_self,pow_zero,
    pow_one,add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  have le := Finset.mem_range.mp hi
  rw [show n + 1 = i + (n - i + 1) by omega,pow_add]
  apply mul_dvd_mul (dvd_refl _)
  exact (pow_dvd_pow (p : R) (show (n-i)+1 ≤ p^(n-i) from
    (Nat.lt_two_pow_self).succ_le.trans (Nat.pow_le_pow_left hp.out.two_le _))).trans
      (pow_dvd_pow_of_dvd (h i le) _)

/-- The last ghost component of a Witt vector has the same divisibility
as the preceding components up to the length of the initial segment. -/
theorem ghost_dvd (x : WittVector p R) (n : ℕ)
    (h : ∀ i < n, (p : R) ^ n ∣ ghostComponent i x) :
    (p : R) ^ n ∣ ghostComponent n x := by
  have hi (i : ℕ) (lt : i < n) : (p : R) ∣ x.coeff i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have a := tail x i fun j hj => ih j hj (hj.trans lt)
      have b := (pow_dvd_pow (p : R) lt).trans (h i lt)
      have c : (p : R) ^ (i + 1) ∣ (p : R) ^ i * x.coeff i := by
        simpa using dvd_sub b a
      rw [pow_succ] at c
      exact (mul_dvd_mul_iff_left (pow_ne_zero i (Nat.cast_ne_zero.mpr hp.out.ne_zero))).mp c
  have a := (pow_dvd_pow (p : R) (Nat.le_succ n)).trans (tail x n hi)
  simpa using dvd_add a (dvd_mul_right ((p : R)^n) (x.coeff n))

/-- Apply the preceding statement to an arbitrary list of integral
complex eigenvalues. -/
theorem sums {ι : Type*} [Fintype ι] (z : ι → ℂ) (iz : ∀ i, IsIntegral ℤ (z i))
    (n : ℕ) (h : ∀ i < n, IsIntegral ℤ ((∑ j, z j ^ p ^ i) / (p : ℂ)^n)) :
    IsIntegral ℤ ((∑ j, z j ^ p ^ n) / (p : ℂ)^n) := by
  let A := integralClosure ℤ ℂ
  let x : WittVector p A := ∑ j, teichmuller p (⟨z j,iz j⟩ : A)
  have tr (i) : ((ghostComponent i x : A) : ℂ) = ∑ j, z j ^ p ^ i := by
    change A.val (ghostComponent i x) = _
    simp only [x,map_sum,ghostComponent_teichmuller,map_pow]
    rfl
  have den : (p : ℂ)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have test (i) : (p : A)^n ∣ ghostComponent i x ↔
      IsIntegral ℤ ((∑ j, z j ^ p ^ i) / (p : ℂ)^n) := by
    constructor
    · rintro ⟨a,ha⟩
      have eq : (∑ j, z j ^ p ^ i) / (p : ℂ)^n = a := by
        rw [div_eq_iff den,← tr,ha,Subalgebra.coe_mul,Subalgebra.coe_pow,mul_comm]
        rfl
      rw [eq]
      exact a.property
    · intro hv
      refine ⟨⟨_,hv⟩,?_⟩
      apply Subtype.ext
      change ((ghostComponent i x : A) : ℂ) = (p : ℂ)^n * ((∑ j, z j ^ p ^ i) / (p : ℂ)^n)
      rw [tr,mul_div_cancel₀ _ den]
  exact (test n).mp (ghost_dvd x n fun i hi => (test i).mpr (h i hi))

theorem zero_of_all {z : ℂ} (h : ∀ n : ℕ, IsIntegral ℤ (z / (p : ℂ)^n)) : z = 0 := by
  by_contra nz
  have iz : IsIntegral ℤ z := by simpa using h 0
  obtain ⟨b,hb,ib⟩ := iz.isAlgebraic.inv.exists_integral_multiple
  rw [zsmul_eq_mul] at ib
  let n := b.natAbs
  have dvd : (p : ℤ) ^ n ∣ b := by
    apply dvd_of_integral_div (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    rw [Int.cast_pow,Int.cast_natCast]
    convert ib.mul (h n) using 1
    field_simp
  have lt : b.natAbs < p ^ n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le _)
  have le := Int.natAbs_le_of_dvd_ne_zero dvd hb
  simp only [Int.natAbs_pow,Int.natAbs_natCast] at le
  exact lt.not_ge le


/-- A trace interpolation system for a scaled idempotent of square
`d e`. Each list of eigenvalues models a degree `m * p^n` rotation
of an object congruent to `e` modulo `p^n`. -/
def Interpolation (f : ℕ → ℂ) (d p : ℕ) : Prop :=
  ∀ m n : ℕ, 0 < m → ∃ t : ℕ, ∃ z : Fin t → ℂ, (∀ i, IsIntegral ℤ (z i)) ∧
    ∀ i ≤ n, IsIntegral ℤ (((∑ j, z j ^ p ^ i) -
      (d : ℂ) ^ (p ^ i - 1) * f (m * p^(n-i))) / (p : ℂ)^n)

/-- Descent of a vanishing identity through a prime not dividing the scale. -/
theorem down {f : ℕ → ℂ} {d : ℕ} (cop : p.Coprime d) (tr : Interpolation f d p)
    (m : ℕ) (hm : 0 < m) (int : IsIntegral ℤ (f m))
    (h : ∀ k : ℕ, 0 < k → f (m * p * k) = 0) : f m = 0 := by
  apply zero_of_all (p := p)
  intro n
  obtain ⟨t,z,iz,ht⟩ := tr m n hm
  have pre (i : ℕ) (hi : i < n) : IsIntegral ℤ ((∑ j, z j ^ p ^ i) / (p : ℂ)^n) := by
    have a := ht i hi.le
    rw [show n - i = (n-i-1)+1 by omega,pow_succ',← mul_assoc,
      h _ (pow_pos hp.out.pos _),mul_zero,sub_zero] at a
    exact a
  have c := (sums z iz n pre).sub (ht n le_rfl)
  rw [Nat.sub_self,pow_zero,mul_one,← sub_div,sub_sub_cancel] at c
  obtain ⟨a,b,e⟩ := ((cop.pow_left n).pow_right (p^n-1)).isCoprime
  have ec : (a : ℂ) * (p : ℂ)^n + b * (d : ℂ)^(p^n-1) = 1 := by exact_mod_cast e
  have den : (p : ℂ)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  convert ((isIntegral_intCast a).mul int).add ((isIntegral_intCast b).mul c) using 1
  field_simp
  linear_combination - f m * ec


/-- Remove arbitrary factors relatively prime to the scale. -/
theorem descend {f : ℕ → ℂ} {d : ℕ}
    (int : ∀ m : ℕ, 0 < m → IsIntegral ℤ (f m))
    (tr : ∀ p : ℕ, p.Prime → p.Coprime d → Interpolation f d p)
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (cop : k.Coprime d)
    (h : ∀ t : ℕ, 0 < t → f (m * k * t) = 0) : f m = 0 := by
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases one : k = 1
    · simpa [one] using h 1 Nat.one_pos
    let p := k.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have dvd : p ∣ k := Nat.minFac_dvd k
    let : Fact p.Prime := ⟨prime⟩
    have cp := Nat.Coprime.of_dvd_left dvd cop
    apply down cp (tr p prime cp) m hm (int _ hm)
    intro t ht
    have pos : 0 < k/p := Nat.div_pos (Nat.le_of_dvd hk dvd) prime.pos
    apply ih (k/p) (Nat.div_lt_self hk prime.one_lt) (m*p*t)
      (mul_pos (mul_pos hm prime.pos) ht) pos (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd dvd) cop)
    intro u hu
    rw [show m * p * t * (k / p) * u = m * k * (t * u) by
      rw [show m * p * t * (k / p) = m * (p * (k/p)) * t by ring, Nat.mul_div_cancel' dvd,mul_assoc]]
    exact h _ (mul_pos ht hu)

end CatLib.WittTrace
