/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:48:54 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticPhase.Coprime

/-! # The phase of a quadratic sum at a multiple of four -/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticPhase
open AddChar Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ}
 {w : ℂ}

theorem half (p : IsPrimitiveRoot w (4*n)) :
    series (4*n) w = 2 * ∑ i ∈ Finset.range (2*n), w^(i^2) := by
  rw [series,show 4*n = 2*n+2*n by omega,Finset.sum_range_add,two_mul (∑ i ∈ Finset.range (2*n), w^(i^2))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show (2*n+i)^2 = 4*n*(n+i)+i^2 by ring,pow_add,pow_mul,p.pow_eq_one,one_pow,one_mul]

private theorem pairs (f : ℕ → ℂ) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), f i = ∑ i ∈ Finset.range m, (f (2*i)+f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ,add_assoc]

theorem reduce (p : IsPrimitiveRoot w (4*(4*n))) (hn : 0 < n) :
    series (4*(4*n)) w = 2 * series (4*n) (w^4) := by
  have a : w^(8*n) = -1 := (p.pow (by omega) (show 4*(4*n) = 8*n*2 by ring)).eq_neg_one_of_two_right
  rw [half p,half (p.pow (by omega) rfl),show 2*(4*n) = 4*n+4*n by omega,
    Finset.sum_range_add,← Finset.sum_add_distrib]
  have b (i : ℕ) : w^((4*n+i)^2) = (-1:ℂ)^i * w^(i^2) := by
    rw [show (4*n+i)^2 = 4*(4*n)*n+(8*n*i+i^2) by ring,pow_add,pow_mul,
      p.pow_eq_one,one_pow,one_mul,pow_add,pow_mul,a]
  simp_rw [b]
  rw [show 4*n = 2*(2*n) by omega,pairs]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ (-1:ℂ) (2*i),pow_mul (-1:ℂ),show (-1:ℂ)^2=1 by norm_num,
    one_pow,← pow_mul,show (2*i)^2=4*i^2 by ring]
  ring

theorem small (hn : n = 1 ∨ n = 2) (p : IsPrimitiveRoot w (4*n)) :
    series (4*n) w = w^n * conj (series (4*n) w) := by
  have a : w * conj w = 1 := by
    rw [← inv_eq_conj (norm_eq_one_of_pow_eq_one p.pow_eq_one (by omega)),
      mul_inv_cancel₀ (p.ne_zero (by omega))]
  have b : w^(2*n) = -1 := (p.pow (by omega) (show 4*n=2*n*2 by ring)).eq_neg_one_of_two_right
  rw [half p]
  rw [map_mul,map_ofNat]
  rcases hn with rfl | rfl
  · norm_num [Finset.sum_range_succ]
    linear_combination -2*a
  · norm_num at b
    norm_num [Finset.sum_range_succ,show w^9=w by rw [show 9=8+1 by rfl,pow_succ,
      show w^8=1 from p.pow_eq_one,one_mul],b]
    linear_combination -4*w*a

private theorem combine {d m : ℕ} (hd : d = 1 ∨ d = 2) (hm : Odd m)
    (p : IsPrimitiveRoot w (4*(d*m))) :
    series (4*(d*m)) w = w^(d*m) * conj (series (4*(d*m)) w) := by
  have hp : 0 < m := hm.pos
  have h : Nat.Coprime (4*d) m := by
    rcases hd with rfl | rfl
    · exact hm.coprime_two_left.pow_left 2
    · exact hm.coprime_two_left.pow_left 3
  have : NeZero m := ⟨by omega⟩
  have : NeZero (4*d) := ⟨by omega⟩
  have pos : 0 < 4*(d*m) := by rcases hd with rfl | rfl <;> omega
  have a : IsPrimitiveRoot (w^(m^2)) (4*d) := by
    rw [pow_two,pow_mul]
    exact (p.pow pos (by ring : 4*(d*m)=m*(4*d))).pow_of_coprime _ h.symm
  have b : IsPrimitiveRoot (w^((4*d)^2)) m := by
    rw [pow_two,pow_mul]
    exact (p.pow pos (by ring : 4*(d*m)=4*d*m)).pow_of_coprime _ h
  have c : (w^(m^2))^d * (-1:ℂ)^(m/2) = w^(d*m) := by
    have r : w^(2*(d*m)) = -1 :=
      (p.pow pos (show 4*(d*m)=2*(d*m)*2 by ring)).eq_neg_one_of_two_right
    have e : m = 2*(m/2)+1 := by obtain ⟨i,hi⟩ := hm; omega
    rw [← pow_mul,show m^2*d = 2*(d*m)*(m/2)+d*m by
          linear_combination (d*m)*e,
      pow_add,pow_mul,r,mul_right_comm,← pow_add,← two_mul,pow_mul]
    norm_num
  rw [← mul_assoc 4, factor (by rwa [mul_assoc]) h,map_mul]
  conv_lhs => rw [small hd a,odd hm b]
  rw [← c]
  ring

theorem even (p : IsPrimitiveRoot w (4*n)) (hn : 0 < n) :
    series (4*n) w = w^n * conj (series (4*n) w) := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨j,rfl⟩ | ho
    · rw [← two_mul] at p ⊢
      rcases Nat.even_or_odd j with ⟨m,rfl⟩ | ho
      · rw [show 2*(m+m) = 4*m by omega] at p ⊢
        rw [reduce p (by omega),map_mul,map_ofNat,pow_mul w 4]
        conv_lhs => rw [ih m (by omega) (p.pow (by omega) rfl) (by omega)]
        ring
      · exact combine (.inr rfl) ho p
    · simpa using combine (.inl rfl) ho (w:=w) (by simpa)

end CatLib.QuadraticPhase
