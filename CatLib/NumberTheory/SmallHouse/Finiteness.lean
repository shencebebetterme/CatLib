/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:52:03 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.PrimePower
public import CatLib.NumberTheory.SmallHouse.Seventeen
public import CatLib.NumberTheory.SmallHouse.Maximum

/-! # A common explicit conductor and finiteness above two -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- A conductor bound before treating primes from 5 through 13. -/
def modulus : ℕ := 8*9*5*7*11*13

theorem modulus_pos : 0 < modulus := by decide

private theorem small_prime_dvd {p : ℕ} (hp : p.Prime) (lt : p < 17) : p ∣ modulus := by
  have all : ∀ p : Fin 17, p.val.Prime → p.val ∣ modulus := by decide +kernel
  exact all ⟨p,lt⟩ hp

variable {x : ℂ} {n : ℕ}

theorem Small.minimal_dvd (small : Small x) (h5 : x^2 ≠ 5) (hn : 0 < n) (hx : x ∈ R n)
    (min : ∀ m, 0 < m → x ∈ R m → n ≤ m) : n ∣ modulus := by
  apply (Nat.factorization_prime_le_iff_dvd hn.ne' modulus_pos.ne').mp
  intro p prime
  by_cases hd : p ∣ n
  swap
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  have lt : p < 17 := by
    by_contra! large
    obtain ⟨a,e⟩ := hd
    rw [Nat.mul_comm] at e
    have pa : 0 < a := Nat.pos_of_ne_zero (fun z => by simp [z] at e; omega)
    have le := min a pa (small.large_prime h5 pa prime large (e ▸ hx))
    nlinarith
  by_cases two : p = 2
  · subst p
    have h : ¬ 2^4 ∣ n := by
      rintro ⟨a,e⟩
      have pa : 0 < a := by omega
      have l := min _ (by omega : 0 < a*2*4)
        (small.eight h5 (by omega : 0 < a*2) (dvd_mul_left _ _)
          (by rw [show a*2*8 = n by omega]; exact hx))
      omega
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hn.ne'] at h
    exact le_trans (by omega : n.factorization 2 ≤ 3)
      ((Nat.prime_two.pow_dvd_iff_le_factorization modulus_pos.ne').mp (by decide))
  by_cases three : p = 3
  · subst p
    have h : ¬ 3^3 ∣ n := by
      rintro ⟨a,e⟩
      have l := min _ (by omega : 0 < a*3*3)
        (small.nine h5 (by omega : 0 < a*3) (dvd_mul_left _ _)
          (by rw [show a*3*9 = n by omega]; exact hx))
      omega
    rw [Nat.prime_three.pow_dvd_iff_le_factorization hn.ne'] at h
    exact le_trans (by omega : n.factorization 3 ≤ 2)
      ((Nat.prime_three.pow_dvd_iff_le_factorization modulus_pos.ne').mp (by decide))
  have hp : 5 ≤ p := by
    by_contra! h
    interval_cases p <;> contradiction
  have h : ¬ p^2 ∣ n := by
    rintro ⟨a,e⟩
    have eq : n = a*p*p := by rw [e]; ring
    have pa : 0 < a*p := Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at eq; omega)
    have le := min _ pa (small.repeated h5 pa prime hp (dvd_mul_left _ _) (eq ▸ hx))
    nlinarith
  rw [prime.pow_dvd_iff_le_factorization hn.ne'] at h
  exact le_trans (by omega : n.factorization p ≤ 1)
    (prime.factorization_pos_of_dvd modulus_pos.ne' (small_prime_dvd prime lt))

theorem Small.common (small : Small x) (h : IsCyclotomicInteger x) (h5 : x^2 ≠ 5) :
    x ∈ R modulus := by
  obtain ⟨hn,hx⟩ := Nat.find_spec (conductor h)
  have dv := small.minimal_dvd h5 hn hx (fun m hm mem => Nat.find_min' (conductor h) ⟨hm,mem⟩)
  exact ring_mono dv hx

theorem finite_fixed_conductor (hn : 0 < n) (B : ℝ) :
    {x : ℂ | x ∈ R n ∧ ∀ σ : Aut, ‖σ x‖ ≤ B}.Finite := by
  obtain ⟨A⟩ := sample hn
  apply (finite_house_degree A.size B).subset
  rintro x ⟨hx,b⟩
  have i := integral hn hx
  refine ⟨i,?_,b⟩
  let j : Fin A.size := ⟨0,A.nonempty⟩
  have le : orbit x ⊆ univ.image (fun t => A.g t x) := by
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem_orbit i).mp hy
    obtain ⟨π,h⟩ := A.perm (σ.trans (A.g j).symm)
    exact mem_image.mpr ⟨π j,mem_univ _,(h j x hx).trans ((A.g j).apply_symm_apply _)⟩
  exact (card_le_card le).trans (card_image_le.trans (by simp))

/-- Uniformly over all conductors and degrees there are finitely many
real cyclotomic integers of absolute value above two and house at most 76/33. -/
theorem finite_small : {x : ℂ | IsCyclotomicInteger x ∧ Small x}.Finite := by
  have exceptions : {x : ℂ | x^2 = 5}.Finite := by
    apply ((X^2 - 5 : ℂ[X]).roots.toFinset.finite_toSet).subset
    intro x hx
    have ne : (X^2 - 5 : ℂ[X]) ≠ 0 := by
      intro h
      have e := congrArg (Polynomial.eval (0:ℂ)) h
      norm_num at e
    simpa [mem_roots ne,IsRoot.def] using (show x^2 - 5 = 0 from sub_eq_zero.mpr hx)
  apply (exceptions.union (finite_fixed_conductor modulus_pos (76/33))).subset
  rintro x ⟨h,s⟩
  exact or_iff_not_imp_left.mpr fun ne => ⟨s.common h ne,s.bound⟩

end CatLib.CyclotomicMean
