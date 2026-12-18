/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:48:44 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Trace

/-! # Integral Gram matrices for the normalized trace -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable (B : Sample 420)

def residue (i : Index) :=
  15*((splitIndex i).1.val+1) + 35*((splitIndex i).2.1.val+1) + 21*((splitIndex i).2.2.val+1)

def sign (s : Bool) : ℤ := if s then -1 else 1

def gram (s : Bool) (i j : Index) : ℤ :=
  sign s * ram (residue i + residue j) + ram (residue i + (210 - residue j))

def qform (G : Index → Index → ℤ) (a : Index → ℤ) :=
  ∑ i, ∑ j, a i * a j * G i j

theorem root_split (s : Bool) (i : Index) :
    ζ^expIndex s i = phase s * oddRoot^residue i := by
  unfold phase oddRoot
  rw [← pow_mul,← pow_add]
  congr 1
  unfold expIndex residue
  ring

private theorem product_avg (s : Bool) (i j : Index) :
    48 * avg B (ζ^expIndex s i * ζ^expIndex s j) =
      (sign s:ℂ) * (ram (residue i + residue j):ℂ) := by
  rw [root_split,root_split,mul_mul_mul_comm,← sq,← pow_add]
  cases s
  · simpa [phase,sign] using odd_avg B (residue i + residue j)
  rw [true_phase,Complex.I_sq,neg_one_mul,show avg B (-(oddRoot^(residue i + residue j))) =
    -avg B (oddRoot^(residue i + residue j)) by simp [avg,neg_div]]
  simp [sign,← odd_avg B]

private theorem quotient_avg (s : Bool) (i j : Index) :
    48 * avg B (ζ^expIndex s i * conj (ζ^expIndex s j)) =
      (ram (residue i + (210 - residue j)):ℂ) := by
  have inv : conj (oddRoot^residue j) = oddRoot^(210-residue j) := by
    rw [← Complex.inv_eq_conj (by rw [norm_pow,
      Complex.norm_eq_one_of_pow_eq_one odd_prim.pow_eq_one (by decide),one_pow])]
    have h : residue j ≤ 210 := by unfold residue; omega
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_add,Nat.sub_add_cancel h,
      show 210 = 105*2 by decide,pow_mul,odd_prim.pow_eq_one,one_pow])).symm
  have e : phase s * conj (phase s) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase,norm_pow,
      Complex.norm_eq_one_of_pow_eq_one prim.pow_eq_one (by decide)]
    simp
  rw [root_split,root_split,map_mul,mul_mul_mul_comm,e,one_mul,inv,← pow_add,odd_avg]

theorem gram_entry (s : Bool) (i j : Index) :
    24 * avg B (tracePair (ζ^expIndex s i) * tracePair (ζ^expIndex s j)) = (gram s i j:ℂ) := by
  have e (x y : ℂ) : tracePair x * tracePair y = tracePair (x*y) + tracePair (x*conj y) := by
    simp only [tracePair,map_mul,starRingEnd_self_apply]
    ring
  have t {x : ℂ} (m : x ∈ R 420) : avg B (tracePair x) = 2*avg B x := by
    rw [tracePair,avg_add,show avg B (conj x) = avg B x from
      avg_perm B (Complex.conjAe.restrictScalars ℚ) m,two_mul]
  have mem (i : Index) := pow_mem (root_mem prim.pow_eq_one) (expIndex s i)
  rw [e,avg_add,t (mul_mem (mem i) (mem j)),t (mul_mem (mem i) (conj_mem (mem j))),
    gram,Int.cast_add,Int.cast_mul]
  linear_combination product_avg B s i j + quotient_avg B s i j

private theorem avg_sum (f : Index → ℂ) : avg B (∑ i, f i) = ∑ i, avg B (f i) := by
  simp only [avg,map_sum,← sum_div]
  rw [sum_comm]

private theorem avg_int (z : ℤ) (x : ℂ) : avg B (z*x) = z*avg B x := by
  simp only [avg,map_mul,map_intCast,← mul_sum,mul_div_assoc]

theorem gram_eval (s : Bool) (a : Index → ℤ) :
    24 * avg B (value s a * value s a) = (qform (gram s) a : ℂ) := by
  simp only [value,qform,sum_mul,mul_sum,avg_sum,Int.cast_sum,Int.cast_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm,← Int.cast_mul,avg_int,mul_left_comm,gram_entry,Int.cast_mul]

theorem gram_lt (s : Bool) (a : Index → ℤ) (small : Small (value s a))
    (hx : value s a ∈ R 420) (h5 : value s a ^ 2 ≠ 5) : qform (gram s) a < 92 := by
  obtain ⟨A⟩ := sample (by decide : 0 < 420)
  have av : (A.mass (value s a) : ℂ) = avg A (value s a * value s a) := by
    nth_rw 3 [← small.real]
    simp only [Sample.mass,avg,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
      norm_sq_cast A.pos hx]
  have cast : 24 * A.mass (value s a) = (qform (gram s) a:ℝ) := by
    have h := gram_eval A s a
    rw [← av] at h
    exact_mod_cast h
  exact_mod_cast (by linarith [small.mass h5 A hx] : (qform (gram s) a:ℝ) < 92)

end CatLib.CyclotomicMean.Lattice
