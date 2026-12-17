/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:45:26 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic

/-! # The periodic moment estimate on the fortieth roots of unity

The mixed frequencies 5a+8b, for 1≤a≤7 and 1≤b≤4, avoid both moduli.
Their weighted sum gives a nonnegative function whose values at 1 and −1
are 5 and 3 after normalization. Only ordinary geometric sums are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistMoments
open scoped Classical

private def freq (a : Fin 7) (b : Fin 4) : ℕ := 5*(a.val+1)+8*(b.val+1)
private def coeff (a : Fin 7) : ℤ := 5+3*(-1)^(a.val+1)
private def kernel (z : ℂ) : ℂ := ∑ a : Fin 7, ∑ b : Fin 4, (coeff a:ℂ)*z^(freq a b)
private def tail (n : ℕ) (z : ℂ) : ℂ := ∑ i : Fin n,z^(i.val+1)

private theorem tail_at_root (n : ℕ) {z : ℂ} (torsion : z^(n+1)=1) :
    tail n z=if z=1 then (n:ℂ) else -1 := by
  by_cases unit : z=1
  · simp [tail,unit]
  rw [ite_eq_right unit]
  have h := geom_sum_mul z (n+1)
  rw [torsion,sub_self] at h
  have sum := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr unit)
  rw [Finset.sum_range_succ',pow_zero] at sum
  apply eq_neg_of_add_eq_zero_left
  rw [Finset.sum_range (fun k => z^(k+1))] at sum
  exact sum

private theorem kernel_product (z : ℂ) :
    kernel z=(5*tail 7 (z^5)+3*tail 7 (-(z^5)))*tail 4 (z^8) := by
  have term (a : Fin 7) :
      (coeff a:ℂ)*(z^5)^(a.val+1)=5*(z^5)^(a.val+1)+3*(-(z^5))^(a.val+1) := by
    rw [show -(z^5)=(-1:ℂ)*z^5 by ring,mul_pow]
    push_cast [coeff]; ring
  calc
    _ = (∑ a : Fin 7,(coeff a:ℂ)*(z^5)^(a.val+1))*tail 4 (z^8) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [tail,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [freq,pow_add,pow_mul,pow_mul,mul_assoc]
    _ = _ := by simp only [term,Finset.sum_add_distrib,←Finset.mul_sum,tail]

private theorem kernel_atoms {z : ℂ} (torsion : z^40=1) :
    32*((if z=1 then (5:ℝ) else 0)+(if z= -1 then 3 else 0)) ≤ 32+(kernel z).re := by
  have five : (z^5)^(7+1)=1 := by simpa only [←pow_mul] using torsion
  have neg : (-(z^5))^(7+1)=1 := by simpa only [Even.neg_pow (by decide : Even (7+1))] using five
  have eight : (z^8)^(4+1)=1 := by simpa only [←pow_mul] using torsion
  rw [kernel_product,tail_at_root 7 five,tail_at_root 7 neg,tail_at_root 4 eight]
  by_cases zp : z=1
  · norm_num [zp]
  by_cases zm : z= -1
  · norm_num [zm]
  simp only [ite_eq_right zp,ite_eq_right zm,zero_add,mul_zero]
  by_cases a : z^5=1
  · norm_num [a]; split_ifs <;> norm_num
  by_cases b : -(z^5)=1 <;> by_cases c : z^8=1 <;> norm_num [a,b,c]

set_option maxHeartbeats 800000 in
/-- The atom inequality for the projected periodic measure in §3. -/
theorem forty_twist_atom_bound_by_mass {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (positive : ∀ i,0≤w i) (torsion : ∀ i,z i^40=1)
    (moments : ∀ n : ℕ,0<n → ¬5∣n → ¬8∣n →
      ∑ i,w i*((z i)^n).re=if Even n then 1 else 1/2) :
    5*(∑ i,if z i=1 then w i else 0)+3*(∑ i,if z i= -1 then w i else 0)≤(∑ i, w i)+7/2 := by
  have orders : ∀ (a : Fin 7) (b : Fin 4), 0<freq a b ∧ ¬5∣freq a b ∧ ¬8∣freq a b := by decide +kernel
  have row (a : Fin 7) (b : Fin 4) := moments _ (orders a b).1 (orders a b).2.1 (orders a b).2.2
  have sum : ∑ i,w i*(kernel (z i)).re=112 := by
    calc
      _ = ∑ a : Fin 7,∑ b : Fin 4,(coeff a:ℝ)*(∑ i,w i*((z i)^(freq a b)).re) := by
        simp only [kernel,Complex.re_sum,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
          zero_mul,sub_zero,Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [row]; norm_num [coeff,freq,Fin.sum_univ_succ]
  have point (i) :
      32*(5*(if z i=1 then w i else 0)+3*(if z i= -1 then w i else 0)) ≤
        32*w i + w i*(kernel (z i)).re := by
    have h := mul_le_mul_of_nonneg_left (kernel_atoms (torsion i)) (positive i)
    split_ifs at h ⊢ <;> linarith only [h]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum] at bound
  linarith only [bound]

/-- The atom inequality for the projected periodic measure in §3. -/
theorem forty_twist_atom_bound {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (positive : ∀ i,0≤w i) (torsion : ∀ i,z i^40=1) (mass : ∑ i,w i≤4)
    (moments : ∀ n : ℕ,0<n → ¬5∣n → ¬8∣n →
      ∑ i,w i*((z i)^n).re=if Even n then 1 else 1/2) :
    5*(∑ i,if z i=1 then w i else 0)+3*(∑ i,if z i= -1 then w i else 0)≤15/2 := by
  linarith only [forty_twist_atom_bound_by_mass w z positive torsion moments,mass]

end CatLib.TwistMoments
