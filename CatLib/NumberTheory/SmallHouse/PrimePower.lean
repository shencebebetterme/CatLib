/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:51:10 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Layer

/-! # The two-primary and three-primary bounds for small cyclotomic integers -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {m q l p : ℕ} {x : ℂ}

/-- The relative orbit includes every translate when the base contains
the prime dividing the order of the layer. -/
theorem Small.prime_power (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m)
    (order : Nat.Coprime 2 q ∨ q = 8) (hq : 5 ≤ q)
    (eql : q = l*p) (hd : p ∣ m)
    (cop : ∀ j, Nat.Coprime q j ↔ ¬ p ∣ j) (hx : x ∈ R (m*q)) : x ∈ R (m*l) := by
  have qp : 0 < q := by omega
  have pos := Nat.mul_pos hm qp
  obtain ⟨w,hw⟩ := Sample.primitive pos.ne'
  have hr : IsPrimitiveRoot (w^m) q := hw.pow pos rfl
  obtain ⟨a,ha,e⟩ := expand hm qp hr hx
  have cover (k : ℕ) : ∃ σ : Aut, σ x = eval ((w^m)^k*w) a := by
    have c : m.Coprime (1+m*k) := by simp
    have co : q.Coprime (1+m*k) := (cop _).mpr (fun d => by
      have h := Nat.dvd_gcd hd d
      rw [c.gcd_eq_one,Nat.dvd_one] at h
      have f := (cop 1).mp (by simp)
      exact f (by simp [h]))
    obtain ⟨σ,h⟩ := layer_map hm qp hw.pow_eq_one ha co (by simp [Nat.ModEq])
    exact ⟨σ,by rw [e,h,pow_add,pow_one,pow_mul,mul_comm w]⟩
  obtain ⟨A⟩ := sample pos
  have less := small.mass h5 A hx
  let b (i : Fin q) := w^i.val*a i
  have same (k : Fin q) : A.mass (eval ((w^m)^k.val) b) = A.mass x := by
    obtain ⟨σ,h⟩ := cover k.val
    rw [← A.mass_perm σ hx,h]
    congr 1
    simp only [eval,b,mul_pow,pow_right_comm (w^m) k.val,mul_assoc]
  have eq := A.parseval_mass qp hr b
  have term (i) : A.mass (b i) = A.mass (a i) :=
    A.mass_unit (by rw [pow_right_comm,hw.pow_eq_one,one_pow]) pos _
  simp only [same,term,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.mpr qp.ne') eq] at less
  have lt := (A.count (fun i => ring_mono (dvd_mul_right m q) (ha i))).trans_lt less
  have card : (supportOf a).card < 4 := by exact_mod_cast (by linarith : ((supportOf a).card:ℝ) < 4)
  have omitFreq := small.frequency hm order hq hr hw.pow_eq_one ha (by omega) 0
    (by simpa using e) (fun k _ _ => cover k)
  rw [e,eval]
  apply sum_mem
  intro i _
  by_cases hi : a i = 0
  · rw [hi,mul_zero]; exact zero_mem _
  have dvd : p ∣ i.val := by
    by_contra ne
    exact omitFreq i hi ((cop _).mpr ne).symm
  apply mul_mem _ (ring_mono (dvd_mul_right _ _) (ha i))
  apply root_mem
  obtain ⟨k,hk⟩ := dvd
  rw [hk,← pow_mul,show p*k*(m*l) = m*q*k by rw [eql]; ring,pow_mul,hw.pow_eq_one,one_pow]

theorem Small.eight (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m) (even : 2 ∣ m)
    (hx : x ∈ R (m*8)) : x ∈ R (m*4) := by
  apply small.prime_power h5 hm (.inr rfl) (by decide) (by decide : 8 = 4*2) even _ hx
  intro j
  rw [show 8 = 2^3 by decide,Nat.coprime_pow_left_iff (by decide),Nat.prime_two.coprime_iff_not_dvd]

theorem Small.nine (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m) (hd : 3 ∣ m)
    (hx : x ∈ R (m*9)) : x ∈ R (m*3) := by
  apply small.prime_power h5 hm (.inl (by decide)) (by decide) (by decide : 9 = 3*3) hd _ hx
  intro j
  rw [show 9 = 3^2 by decide,Nat.coprime_pow_left_iff (by decide),Nat.prime_three.coprime_iff_not_dvd]

end CatLib.CyclotomicMean
