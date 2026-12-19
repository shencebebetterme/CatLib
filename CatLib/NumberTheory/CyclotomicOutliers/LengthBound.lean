/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:55:07 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicLength

/-! # A computable length bound for sums of roots of unity -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 850000
variable {N M : ℕ} {x z : ℂ}
set_option backward.isDefEq.respectTransparency false
/-- At conductor n, one can pay for all prime layers at once. -/
theorem Sample.conductor_length {n : ℕ} (hn : 0 < n) (t : ℕ)
    (A : Sample N) (dv : n ∣ N) (hx : x ∈ R n) (ht : 2 * A.mass x ≤ t) :
    Short (n * (n*t+1)) x := by
  induction n using Nat.strong_induction_on generalizing x t with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      obtain ⟨a,rfl⟩ := integer_of_fixed_complex (integral (by decide) hx) fun σ =>
        ring_ext (σ := σ.toRingEquiv.toRingHom) (τ := RingHom.id ℂ)
          (fun z hz => by rw [show z = 1 by simpa using hz,map_one,map_one]) hx
      have eq : A.mass (a:ℂ) = (a:ℝ)^2 := by
        have ne : (A.size:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.nonempty.ne'
        simp [mass,Complex.norm_intCast,sq_abs,ne]
      rw [eq] at ht
      have le : a.natAbs ≤ t+1 := by
        have h : |(a:ℝ)| ≤ (t:ℝ)+1 := by rw [abs_le];constructor <;> nlinarith
        have b : |a| ≤ (t:ℤ)+1 := by exact_mod_cast h
        rw [← Int.natCast_natAbs] at b
        omega
      cases a with
      | ofNat a =>
        exact ⟨Fin a,inferInstance,fun _ => 1,by simpa using le,
          fun _ => isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,one_pow _⟩,by simp⟩
      | negSucc a =>
        exact ⟨Fin (a+1),inferInstance,fun _ => -1,by simpa using le,
          fun _ => isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩,by simp⟩
    obtain ⟨p,hp,m,e⟩ := Nat.exists_prime_and_dvd one
    rw [Nat.mul_comm] at e
    subst n
    have hm := Nat.pos_of_mul_pos_right hn
    obtain ⟨E⟩ := A.expansion hm hp dv hx
    have lt := lt_mul_of_one_lt_right hm hp.one_lt
    have le : m * (2*t) ≤ m*p*t := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right t (Nat.mul_le_mul_left m hp.two_le)
    rw [show m*p*(m*p*t+1) = p*(m*(m*p*t+1)) by ring]
    refine E.assemble p (by simpa using card_le_univ E.support) fun i _ => ?_
    apply Short.mono (L := m*(m*(2*t)+1)) _ (Nat.mul_le_mul_left m (Nat.add_le_add_right le 1))
    apply ih m lt hm _ ((dvd_mul_right _ _).trans dv) (E.mem i)
    have l := (single_le_sum (f := fun j => A.mass (E.a j)) (fun j _ => A.mass_nonneg _)
      (mem_univ i)).trans (E.bound.trans ht)
    push_cast
    linarith

/-- Every conductor not dividing B has a prime layer which is repeated
or involves a prime not dividing B. -/
theorem excess_factor {n B : ℕ} (nd : ¬ n ∣ B) :
    ∃ p m : ℕ, p.Prime ∧ n = m*p ∧ (p ∣ m ∨ ¬ p ∣ B) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at nd
  push Not at nd
  obtain ⟨p,k,hp,e,bad⟩ := nd
  cases k with
  | zero => simp at bad
  | succ k =>
    rw [pow_succ] at e
    obtain ⟨l,hl⟩ := e
    rw [mul_right_comm] at hl
    refine ⟨p,_,hp,hl,?_⟩
    cases k with
    | zero => exact .inr (by simpa using bad)
    | succ k => exact .inl (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
/-- B contains every prime up to T(T+1). Above B, each splitting step
decreases the budget by one. Nonsplitting steps do not increase length. -/
theorem Sample.length_bound (A : Sample N) {T B : ℕ} (hB : 0 < B)
    (small : ∀ p : ℕ, p.Prime → p ≤ T*(T+1) → p ∣ B)
    {n : ℕ} (hn : 0 < n) (dv : n ∣ N) (hx : x ∈ R n)
    {t : ℕ} (ht : t ≤ T) (bound : 2 * A.mass x ≤ t) :
    Short ((T+1)^t * (B * (B*T+1))) x := by
  induction n using Nat.strong_induction_on generalizing t x with
  | h n ih =>
    by_cases b : n ∣ B
    · have l := Nat.le_of_dvd hB b
      exact (A.conductor_length hn t dv hx bound).mono
        ((Nat.mul_le_mul l (Nat.add_le_add_right (Nat.mul_le_mul l ht) _)).trans
          (Nat.le_mul_of_pos_left _ (by positivity)))
    obtain ⟨p,m,hp,e,extra⟩ := excess_factor b
    subst n
    have hm := Nat.pos_of_mul_pos_right hn
    have sub := (dvd_mul_right m p).trans dv
    obtain ⟨E⟩ := A.expansion hm hp dv hx
    by_cases split : 1 < E.support.card
    · have big : p ∣ m ∨ t * (t+1) < p := extra.imp_right fun nd =>
        lt_of_not_ge fun le => nd (small p hp (le.trans (Nat.mul_le_mul ht (Nat.succ_le_succ ht))))
      have card : E.support.card ≤ t := by
        exact_mod_cast (E.card_le sub).trans (E.bound.trans bound)
      have pos : 0 < t := by omega
      rw [show (T+1)^t = (T+1)*(T+1)^(t-1) from by rw [← pow_succ',Nat.sub_add_cancel pos],mul_assoc]
      refine E.assemble (T+1) (by omega) fun i hi => ?_
      have a := E.decrease sub t bound big split hi
      apply ih m (lt_mul_of_one_lt_right hm hp.one_lt) hm sub (E.mem i) (by omega)
      rw [Nat.cast_sub pos,Nat.cast_one]
      linarith
    have single := le_of_not_gt split
    simpa only [one_mul] using E.assemble 1 single (fun i hi =>
      ih m (lt_mul_of_one_lt_right hm hp.one_lt) hm sub (E.mem i) ht
        (by rw [E.single single i hi];exact bound))

def lengthCap (H : ℕ) : ℕ :=
  let T := 2*H^2
  let B := (T*(T+1)).factorial
  (T+1)^T * (B*(B*T+1))

theorem short_of_house {H : ℕ} (h : IsCyclotomicInteger x)
    (bound : ∀ σ : Aut, ‖σ x‖ ≤ H) : Short (lengthCap H) x := by
  obtain ⟨n,z,hn,hz,hx⟩ := h
  obtain ⟨A⟩ := sample hn
  let T := 2*H^2
  apply A.length_bound (T := T) (Nat.factorial_pos (T*(T+1)))
    (fun p hp le => Nat.dvd_factorial hp.pos le) hn dvd_rfl _ le_rfl
  · have a := A.mass_le (fun σ => pow_le_pow_left₀ (norm_nonneg _) (bound σ) 2)
    unfold T
    push_cast
    linarith
  exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (root_mem hz.pow_eq_one))) hx

end CatLib.CyclotomicMean
