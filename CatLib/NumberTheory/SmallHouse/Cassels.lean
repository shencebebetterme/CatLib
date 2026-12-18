/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:55:12 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Sparsity
public import CatLib.NumberTheory.CyclotomicLength

/-! # Cassels's lower bounds for the mean square -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {N n p m : ℕ} {x w : ℂ} {a : Fin p → ℂ}

theorem one_term (e : x = eval w a) (nz : x ≠ 0) (k : (supportOf a).card ≤ 1) :
    ∃ i, a i ≠ 0 ∧ x = w^i.val * a i := by
  have ne : (supportOf a).Nonempty := by
    by_contra h
    have z (i) : a i = 0 := by
      by_contra b
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,b⟩⟩
    simp [e,eval,z] at nz
  obtain ⟨i,hi⟩ := ne
  refine ⟨i,(mem_filter.mp hi).2,e.trans ?_⟩
  rw [eval]
  apply sum_eq_single_of_mem i (mem_univ _)
  intro j _ ne
  by_cases z : a j = 0
  · rw [z,mul_zero]
  exact (ne (card_le_one.mp k j (mem_filter.mpr ⟨mem_univ _,z⟩) i hi)).elim

namespace Sample
variable (A : Sample N)

theorem mass_one_conductor (hx : x ∈ R 1) :
    ∃ k : ℤ, x = k ∧ A.mass x = (k:ℝ)^2 := by
  obtain ⟨k,rfl⟩ := integer_of_fixed_complex (integral (by decide) hx) fun σ =>
    ring_ext (σ := σ.toRingEquiv.toRingHom) (τ := RingHom.id ℂ)
      (fun z hz => by rw [show z = 1 by simpa using hz,map_one,map_one]) hx
  have ne : (A.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.nonempty.ne'
  exact ⟨k,rfl,by simp [mass,Complex.norm_intCast,sq_abs,ne]⟩

theorem single_mass (e : x = eval w a) (nz : x ≠ 0) (k : (supportOf a).card ≤ 1)
    (hw : IsOfFinOrder w) :
    ∃ i, a i ≠ 0 ∧ x = w^i.val * a i ∧ A.mass (a i) = A.mass x := by
  obtain ⟨i,ne,h⟩ := one_term e nz k
  obtain ⟨d,pos,root⟩ := isOfFinOrder_iff_pow_eq_one.mp hw
  refine ⟨i,ne,h,?_⟩
  rw [h,A.mass_unit (by rw [pow_right_comm,root,one_pow]) pos]

private theorem support_one (hp : p.Prime) (ha : ∀ i, a i ∈ R N)
    (l : (p:ℝ) * (∑ i, A.mass (a i)) ≤ 2*(p-1:ℝ)*A.mass x)
    (r : ((supportOf a).card : ℝ) * ((p:ℝ) - (supportOf a).card) ≤ (p-1:ℝ)*A.mass x)
    (small : A.mass x < 3/2) : (supportOf a).card ≤ 1 := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have lt := mul_lt_mul_of_pos_left small (sub_pos.mpr pp)
  have c := mul_le_mul_of_nonneg_left (A.count ha) (by positivity : (0:ℝ) ≤ p)
  by_contra! h
  have k : (2:ℝ) ≤ (supportOf a).card := by exact_mod_cast h
  have j : ((supportOf a).card : ℝ) < 3 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ p)]
  have e : (supportOf a).card = 2 := by
    have : (supportOf a).card < 3 := by exact_mod_cast j
    omega
  rw [e] at c r
  norm_num at c r
  have d : (3:ℝ) < p := by linarith
  have h3 : 3 < p := by exact_mod_cast d
  have h5 : 5 ≤ p := by
    by_contra! u
    have : p = 4 := by omega
    subst p
    contradiction
  linarith [show (5:ℝ) ≤ p by exact_mod_cast h5]

/-- Cassels's first gap. A nonzero cyclotomic integer of mean square
strictly below 3/2 is a single root of unity. -/
theorem torsion_of_mass_lt (hn : 0 < n) (dv : n ∣ N) (hx : x ∈ R n)
    (nz : x ≠ 0) (small : A.mass x < 3/2) : IsOfFinOrder x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      obtain ⟨k,rfl,e⟩ := A.mass_one_conductor hx
      have upper : (k:ℝ)^2 < 2 := by linarith
      have b : k^2 < 2 := by exact_mod_cast upper
      have kn : k ≠ 0 := by exact_mod_cast nz
      have eq : k^2 = 1 := by have := sq_pos_of_ne_zero kn; omega
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by exact_mod_cast eq⟩
    obtain ⟨p,hp,m,e⟩ := Nat.exists_prime_and_dvd one
    rw [Nat.mul_comm] at e
    subst n
    have hm := Nat.pos_of_mul_pos_right hn
    have md := (dvd_mul_right m p).trans dv
    have step {w : ℂ} {a : Fin p → ℂ} (ha : ∀ i, a i ∈ R m)
        (hw : IsOfFinOrder w) (eq : x = eval w a) (k : (supportOf a).card ≤ 1) :
        IsOfFinOrder x := by
      obtain ⟨i,ne,h,me⟩ := A.single_mass eq nz k hw
      have t := ih m (lt_mul_of_one_lt_right hm hp.one_lt) hm md (ha i) ne (me.trans_lt small)
      rw [h]
      exact hw.pow.mul t
    by_cases hd : p ∣ m
    · obtain ⟨E⟩ := A.expansion hm hp dv hx
      have le := E.card_le md
      rw [E.exact_of_dvd hd] at le
      have lt : (E.support.card:ℝ) < 2 := by linarith
      have b : E.support.card < 2 := by exact_mod_cast lt
      exact step E.mem E.root E.eq (show E.support.card ≤ 1 by omega)
    obtain ⟨w,a,hw,ha,eq,l,r⟩ := A.center hm hp hd dv hx
    exact step ha (hw.isOfFinOrder hp.ne_zero) eq
      (A.support_one hp (fun i => ring_mono md (ha i)) l r small)

end Sample

end CatLib.CyclotomicMean
