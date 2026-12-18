/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:47:36 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Coordinates

/-! # Normalized traces at squarefree odd conductor -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {N m p : ℕ} {a w : ℂ} (A : Sample N)

def avg (a : ℂ) : ℂ := (∑ i, A.g i a) / A.size

theorem avg_add (a b : ℂ) : avg A (a+b) = avg A a + avg A b := by
  simp only [avg,map_add,sum_add_distrib,add_div]

theorem avg_one : avg A 1 = 1 := by
  simp [avg,A.nonempty.ne']

theorem avg_perm (σ : Aut) (m : a ∈ R N) : avg A (σ a) = avg A a := by
  obtain ⟨π,h⟩ := A.perm σ
  simp only [avg,← h _ _ m]
  rw [Equiv.sum_comp π (fun i => A.g i a)]

def factor (p k : ℕ) : ℤ := if p ∣ k then (p:ℤ)-1 else -1

theorem prime_avg (hm : 0 < m) (hp : p.Prime) (dv : m*p ∣ N) (hd : ¬p ∣ m)
    (hw : IsPrimitiveRoot w p) (ma : a ∈ R m) (k : ℕ) :
    ((p:ℂ)-1)*avg A (w^k*a) = (factor p k:ℂ)*avg A a := by
  have mem := ring_mono dv (mul_mem (ring_mono (dvd_mul_left _ _) (root_mem hw.pow_eq_one))
    (ring_mono (dvd_mul_right _ _) ma))
  have act (j : ℕ) (hj : ¬ p ∣ j) : avg A (w^j*a) = avg A (w*a) := by
    let t := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hd) j 1
    have cop : p.Coprime t.val := hp.coprime_iff_not_dvd.mpr fun h =>
      hj (Nat.modEq_zero_iff_dvd.mp (t.property.1.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
    have top : w^(m*p) = 1 := by rw [Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
    obtain ⟨σ,h,fix⟩ := power_map hm hp.pos top cop t.property.2
    rw [← avg_perm A σ mem,map_mul,h,fix _ ma,pow_eq_pow_of_modEq t.property.1 hw.pow_eq_one]
  by_cases d : p ∣ k
  · obtain ⟨j,rfl⟩ := d
    simp [factor,pow_mul,hw.pow_eq_one]
  rw [act k d,factor,ite_eq_right d]
  have all : ∑ j ∈ range p, avg A (w^j*a) = 0 := by
    unfold avg
    rw [← sum_div,sum_comm]
    simp only [← map_sum,← sum_mul,hw.geom_sum_eq_zero hp.one_lt,zero_mul,map_zero,sum_const_zero,
      zero_div]
  have z := mem_range.mpr hp.pos
  rw [← add_sum_erase _ _ z,pow_zero,one_mul,sum_congr (s₁ := (range p).erase 0)
    (g := fun _ => avg A (w*a)) rfl (fun j hj => act j (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero (mem_erase.mp hj).1) (mem_range.mp (mem_of_mem_erase hj)))),
    sum_const,nsmul_eq_mul,card_erase_of_mem z,card_range,Nat.cast_sub hp.pos,Nat.cast_one] at all
  push_cast
  linear_combination all

def ram (k : ℕ) : ℤ := factor 7 k * factor 5 k * factor 3 k

def oddRoot := ζ^4
theorem odd_prim : IsPrimitiveRoot oddRoot 105 := prim.pow (by decide) (by decide)

theorem odd_avg (B : Sample 420) (k : ℕ) :
    48 * avg B (oddRoot^k) = (ram k:ℂ) := by
  have p7 : IsPrimitiveRoot (oddRoot^15) 7 := odd_prim.pow (by decide) (by decide)
  have p5 : IsPrimitiveRoot (oddRoot^21) 5 := odd_prim.pow (by decide) (by decide)
  have p3 : IsPrimitiveRoot (oddRoot^70) 3 := by
    rw [show 70 = 35*2 by decide,pow_mul]
    exact (show IsPrimitiveRoot (oddRoot^35) 3 from odd_prim.pow (by decide) (by decide)).pow_of_coprime
      _ (by decide)
  have m3 := pow_mem (root_mem p3.pow_eq_one) k
  have m5 : (oddRoot^21)^k * (oddRoot^70)^k ∈ R 15 :=
    mul_mem (ring_mono (by decide : 5 ∣ 15) (pow_mem (root_mem p5.pow_eq_one) k))
      (ring_mono (by decide : 3 ∣ 15) m3)
  have h := prime_avg B (by decide : 0 < 15) (by decide) (by decide) (by decide) p7 m5 k
  have g := prime_avg B (by decide : 0 < 3) (by decide) (by decide) (by decide) p5 m3 k
  have f := prime_avg B (by decide : 0 < 1) (by decide) (by decide) (by decide) p3 (one_mem _) k
  rw [← mul_pow,← mul_pow,← pow_add,← pow_add,show 15+(21+70) = 105+1 by decide,
    pow_succ,odd_prim.pow_eq_one,one_mul] at h
  rw [← mul_pow,← pow_add] at g
  rw [mul_one,avg_one,mul_one] at f
  unfold ram
  push_cast at h g f ⊢
  linear_combination 8*h + 2*(factor 7 k:ℂ)*g + (factor 7 k:ℂ)*(factor 5 k:ℂ)*f

end CatLib.CyclotomicMean.Lattice
