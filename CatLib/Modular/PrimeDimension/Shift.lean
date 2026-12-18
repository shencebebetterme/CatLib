/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:08:57 +08:00
-/
module

public import CatLib.Modular.PrimeDimension.Orbits

/-! # The normalized twist in prime global dimension -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree

open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {I : Type*} [Fintype I] {p : ℕ}

namespace PrimeData
variable (D : PrimeData I p) [Fact (5 ≤ p)]

include D in
theorem coprime : p.Coprime 24 := by
  have c (q : ℕ) (h : q = 2 ∨ q = 3) : p.Coprime q :=
    D.prime.coprime_iff_not_dvd.mpr (fun e => by
      have := (Fact.out : 5 ≤ p)
      have a := Nat.le_of_dvd (by omega : 0 < q) e
      omega)
  exact ((c 2 (.inl rfl)).pow_right 3).mul_right (c 3 (.inr rfl))

theorem normalized_p (i : I) : D.normalized i ^ p = 1 := by
  by_cases e : D.normalized i = 1
  · rw [e,one_pow]
  exact (D.orbit i e Finset.univ fun _ => Finset.mem_univ _).1

include D in
theorem torsion_p {z : ℂ} (h : z^24 = 1) {n : ℕ} (q : z^(p^n) = 1) : z = 1 := by
  have e := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one q) (orderOf_dvd_of_pow_eq_one h)
  rw [(D.coprime.pow_left n).gcd_eq_one,Nat.dvd_one] at e
  exact orderOf_eq_one_iff.mp e

theorem twist_p (i : I) : D.t i ^ p = 1 := by
  have e : D.normalized i = D.t i ^ 24 * D.normalized D.u := by
    rw [normalized,normalized,D.u_twist,div_pow,one_div,inv_pow,div_eq_mul_inv]
  have a := D.normalized_p i
  rw [e,mul_pow,D.normalized_p,mul_one,← pow_mul,mul_comm,pow_mul] at a
  obtain ⟨n,h⟩ := D.period
  exact D.torsion_p a (n := n) (by rw [← pow_mul,mul_comm,pow_mul,h,one_pow])

theorem t_ne (i : I) : D.t i ≠ 0 := by
  intro e
  have h := D.twist_p i
  rw [e,zero_pow D.prime.ne_zero] at h
  exact zero_ne_one h

theorem twist_eq {i j : I} (h : D.normalized i = D.normalized j) : D.t i = D.t j := by
  rw [normalized,normalized,div_pow,div_pow,div_left_inj' (pow_ne_zero _ D.c_ne)] at h
  have eq := D.torsion_p (z := D.t i / D.t j) (by rw [div_pow,h,div_self
    (pow_ne_zero _ (D.t_ne j))]) (n := 1) (by rw [pow_one,div_pow,D.twist_p,D.twist_p,div_one])
  exact (div_eq_one_iff_eq (D.t_ne j)).mp eq

def gaussSum : ℂ := ∑ i, (D.w i:ℂ) * D.t i

omit [Fact (5 ≤ p)] in
theorem gn : D.gaussSum ≠ 0 := by
  have e : D.gaussSum^2 = (p:ℂ) * D.c^6 := D.gauss
  exact fun h => mul_ne_zero (Nat.cast_ne_zero.mpr D.prime.ne_zero : (p:ℂ) ≠ 0)
    (pow_ne_zero 6 D.c_ne) (by rw [← e,h];norm_num)

variable (σ : ℂ ≃ₐ[ℚ] ℂ)

omit [Fact (5 ≤ p)] in
theorem vacuum_action : σ (σ D.c) * D.t (D.perm σ D.u) = D.c := by
  have e := D.twist_perm σ D.u
  rw [D.u_twist,one_div,map_inv₀,map_inv₀,inv_eq_one_div,div_eq_div_iff
    ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr D.c_ne)) D.c_ne,one_mul,mul_comm] at e
  exact e.symm

omit [Fact (5 ≤ p)] in
theorem twist_action (i : I) :
    σ (σ (D.t i)) * D.t (D.perm σ D.u) = D.t (D.perm σ i) := by
  have e := D.twist_perm σ i
  rw [map_div₀,map_div₀,div_eq_div_iff ((map_ne_zero σ).mpr
    ((map_ne_zero σ).mpr D.c_ne)) D.c_ne] at e
  have h := D.vacuum_action σ
  apply mul_right_cancel₀ ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr D.c_ne))
  linear_combination e + σ (σ (D.t i)) * h

omit [Fact (5 ≤ p)] in
theorem gauss_action :
    σ (σ D.gaussSum) * D.t (D.perm σ D.u)^3 = D.gaussSum := by
  let x := D.gaussSum / D.c^3
  have sq : x^2 = p := by
    unfold x gaussSum
    rw [div_pow,D.gauss,← pow_mul,mul_div_cancel_right₀ _ (pow_ne_zero 6 D.c_ne)]
  have e : σ (σ x) = x := by
    have a : (σ x)^2 = x^2 := by rw [← map_pow,sq,map_natCast]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ a with b|b
    · rw [b,b]
    · rw [b,map_neg,b,neg_neg]
  have g : D.gaussSum = x*D.c^3 := (div_mul_cancel₀ _ (pow_ne_zero _ D.c_ne)).symm
  rw [g,map_mul,map_mul,e,map_pow,map_pow,mul_assoc,← mul_pow,D.vacuum_action]

/-- If all labels of nonunit squared dimension have normalized twist one,
the two Galois transformations of the Gauss sum force the vacuum twist to stay fixed. -/
theorem vacuum_trivial (h : ∀ i ∈ D.other, D.normalized i = 1) :
    D.t (D.perm σ D.u) = 1 := by
  have e (j : I) : (D.w (D.perm σ j):ℂ) * D.t j =
      ((D.w (D.perm σ j):ℂ)-1) * D.t (D.perm σ j) + D.t j := by
    by_cases a : D.w j = 1
    · rw [(D.invariant σ j).mpr a];simp
    have b := (D.mem_other j).mpr a
    have d := (D.mem_other (D.perm σ j)).mpr (mt (D.invariant σ j).mp a)
    rw [D.twist_eq ((h _ d).trans (h _ b).symm)]
    ring
  have eq : σ (σ D.gaussSum) * D.t (D.perm σ D.u) = D.gaussSum := by
    unfold gaussSum
    simp only [map_sum,map_mul,D.weight_perm,Finset.sum_mul,mul_assoc,D.twist_action σ]
    rw [Equiv.sum_comp (D.perm σ) (fun j => (D.w (D.perm σ j):ℂ) * D.t j)]
    simp only [e,Finset.sum_add_distrib]
    rw [Equiv.sum_comp (D.perm σ) (fun j => ((D.w j:ℂ)-1)*D.t j)]
    simp [sub_mul,Finset.sum_sub_distrib]
  have w : D.t (D.perm σ D.u)^2 = 1 := by
    have a := D.gauss_action σ
    rw [show 3 = 1+2 by decide,pow_add,pow_one,← mul_assoc,eq] at a
    exact mul_left_cancel₀ D.gn (a.trans (mul_one _).symm)
  exact D.torsion_p (by rw [show 24=2*12 by decide,pow_mul,w,one_pow]) (n:=1)
    (by rw [pow_one,D.twist_p])

theorem shifted (hu : D.normalized D.u ≠ 1) :
    p = 5 ∧ D.ones.card = 2 ∧ D.other.card = 2 := by
  have a := (D.orbit D.u hu D.ones fun τ => (D.mem_ones _).mpr
    ((D.invariant τ _).mpr D.u_weight)).2
  have ex : ∃ i ∈ D.other, D.normalized i ≠ 1 := by
    by_contra! bad
    have c : D.c^24 = 1 := by
      apply pow_twenty_four_of_squared_fixed D.torsion
      intro τ
      simpa [D.vacuum_trivial τ bad] using D.vacuum_action τ
    exact hu (by rw [normalized,D.u_twist,one_div,inv_pow,c,inv_one])
  obtain ⟨i,hi,ne⟩ := ex
  have b := (D.orbit i ne D.other fun τ => (D.mem_other _).mpr
    (mt (D.invariant τ _).mp ((D.mem_other i).mp hi))).2
  have g := D.gap ⟨i,hi⟩
  have odd := D.prime.odd_of_ne_two (by have := (Fact.out : 5 ≤ p); omega)
  obtain ⟨k,hk⟩ := odd
  have := (Fact.out : 5 ≤ p)
  omega

end PrimeData

end CatLib.Codegree
