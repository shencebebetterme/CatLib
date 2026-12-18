/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:00:06 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Enclosures
public import CatLib.NumberTheory.SmallHouse.Lattice.Codes

/-! # Uniform errors for the projected coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
open Harmonic

def Accurate (s : Bool) (k : ℕ) (r : Line) := r.Valid ∧ Nat.Coprime 420 k ∧
  ∀ i : Index, |r.coeff i * 10^19 - approximate (foldIndex 420 (expIndex s i * k))| ≤ 6*10^18

instance (s : Bool) (k : ℕ) (r : Line) : Decidable (Accurate s k r) := by
  unfold Accurate
  infer_instance

theorem accurate_first (s : Bool) : Accurate s 1 (first s) := by cases s <;> decide +kernel
theorem accurate_tests (s : Bool) : ∀ p ∈ tests s, Accurate s p.1 p.2 := by cases s <;> decide +kernel

private theorem vertex_re (j : ℕ) :
    2*(ζ^j).re = 2*Real.cos (foldIndex 420 j * Real.pi/210) := by
  have e := fold_eq 420 j (by decide) 1
  simp only [tone,mul_one] at e
  rw [ζ,e,vertex,← Complex.exp_nat_mul]
  rw [show (↑(foldIndex 420 j) : ℂ)*(2*Real.pi*Complex.I/(↑(420:ℕ):ℂ)) =
    ((foldIndex 420 j * Real.pi/210 : ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

variable {s : Bool} {k : ℕ} {r : Line} {a : Index → ℤ}

theorem Accurate.term (h : Accurate s k r) (σ : Aut) (act : σ ζ = ζ^k) (i : Index) :
    |(r.coeff i:ℝ) - 10^7 * (σ (tracePair (ζ^expIndex s i))).re| ≤ 1 := by
  have mem := pow_mem (root_mem prim.pow_eq_one) (expIndex s i)
  rw [tracePair,map_add,← conj_comm (by decide) mem,Complex.add_re,Complex.conj_re,← two_mul,
    map_pow,act,← pow_mul,Nat.mul_comm k,vertex_re]
  let j := foldIndex 420 (expIndex s i * k)
  have b := approx_bound j (fold_le 420 _)
  have c : |(r.coeff i:ℝ) * 10^19 - (approximate j:ℝ)| ≤ 6*10^18 := by exact_mod_cast h.2.2 i
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp b,abs_le.mp c]

theorem projected (h : Accurate s k r) (lt : qform (gram s) a < 92)
    (σ : Aut) (act : σ ζ = ζ^k) :
    |(r.dot a:ℝ) - 10^7 * (σ (value s a)).re| ≤ 48 := by
  have step (i : Index) : |(a i:ℝ) * r.coeff i -
      10^7 * (σ ((a i:ℂ) * tracePair (ζ^expIndex s i))).re| ≤ 2 := by
    have le : |(a i:ℝ)| ≤ 2 := by rw [abs_le]; exact_mod_cast box s a lt i
    rw [map_mul,map_intCast,← Complex.ofReal_intCast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_left_comm (10^7:ℝ),
      ← mul_sub,abs_mul]
    simpa using mul_le_mul le (h.term σ act i) (abs_nonneg _) (by norm_num)
  simp only [Line.dot,Int.cast_sum,Int.cast_mul,value,map_sum,Complex.re_sum,mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) (fun i _ => step i)).trans
    (by norm_num [Index]))


theorem code_injective (a b : Index → ℤ) (ha : ∀ i, -2 ≤ a i ∧ a i ≤ 2)
    (hb : ∀ i, -2 ≤ b i ∧ b i ≤ 2) (e : code a = code b) : a = b := by
  have narrow : ∀ i, Narrow (offset i) := by decide +kernel
  have parts : ∀ (i j : Index), part (offset i) j = if i = j then 1 else 0 := by decide +kernel
  have read (d : Index → ℤ) (h : ∀ i, -2 ≤ d i ∧ d i ≤ 2) (i : Index) :
      digit (code d) (offset i) = (d i + 2).toNat := by
    rw [code,digit_pack _ (narrow i) _ (fun j => by have := h j; omega)]
    simp [parts]
  funext i
  have l := congrArg (fun x => digit x (offset i)) e
  rw [read a ha,read b hb] at l
  have := ha i
  have := hb i
  omega

theorem signed_dot (h : Accurate s k r) (lt : qform (gram s) a < 92) :
    (r.up (code a) : ℤ) - r.down (code a) = r.dot a := by
  have t := box s a lt
  have d (i) : (a i+2).toNat ≤ 4 := by have := t i; omega
  rw [code,r.exact_dot h.1 d]
  congr 1
  funext i
  have := t i
  omega

theorem no_large (h : Accurate s k r) (lt : qform (gram s) a < 92)
    (small : Small (value s a)) : r.mag (code a) < 23030400 := by
  obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism (by decide : 0 < 420) h.2.1
  have b := abs_le.mp (projected h lt σ (act _ prim.pow_eq_one))
  have l := abs_le.mp ((Complex.abs_re_le_norm _).trans (small.bound σ))
  have q : -(23030400:ℤ) < r.dot a ∧ r.dot a < 23030400 := by
    exact_mod_cast (show -(23030400:ℝ) < r.dot a ∧ (r.dot a:ℝ) < 23030400 by
      constructor <;> linarith)
  rw [← signed_dot h lt] at q
  unfold Line.mag
  omega

theorem candidate_eq (lt : qform (gram s) a < 92) (small : Small (value s a))
    (pos : 2 < (value s a).re) (ok : testCode s (code a) = true) : a = candidate s := by
  have h := accurate_first s
  have e : (AlgEquiv.refl : Aut) ζ = ζ^1 := (pow_one _).symm
  have b : |((first s).dot a : ℝ) - 10^7 * (value s a).re| ≤ 48 :=
    projected h lt (AlgEquiv.refl) e
  have l : (19999900:ℤ) < (first s).dot a := by
    exact_mod_cast (show (19999900:ℝ) < (first s).dot a by linarith [abs_le.mp b])
  rw [← signed_dot h lt] at l
  simp only [testCode,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at ok
  rcases ok with ((w|w)|⟨p,hp,w⟩)|w
  · have t := Nat.le_of_ble_eq_true w
    omega
  · have t := Nat.le_of_ble_eq_true w
    have v := no_large h lt small
    unfold Line.mag at v
    omega
  · exact ((no_large (accurate_tests s p hp) lt small).not_ge (Nat.le_of_ble_eq_true w)).elim
  have cb : ∀ (b : Bool) i, -2 ≤ candidate b i ∧ candidate b i ≤ 2 := by decide +kernel
  exact code_injective _ _ (box s a lt) (cb s) (w.trans (goalCode_eq s))

end CatLib.CyclotomicMean.Lattice
