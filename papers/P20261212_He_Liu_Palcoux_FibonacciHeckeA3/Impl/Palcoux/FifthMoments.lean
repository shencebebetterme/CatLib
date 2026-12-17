/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.FifthLayer

/-! # Separating three twist moments by their fifth-root components -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux.Last
open scoped Classical goldenRatio
set_option maxHeartbeats 650000

theorem radical_ne : 2*(φ : ℂ)-1 ≠ 0 := by
  have h : 2*φ-1 ≠ 0 := by linarith [Real.one_lt_goldenRatio]
  exact_mod_cast h

namespace Layer
variable {L : Type*} [Fintype L] {t : L → ℂ} {w : ℂ} (d : Layer t w)

def part (j : Fin 5) := Finset.univ.filter fun i => d.r i = j
def test (j : Fin 5) (f : ℂ → ℂ) := ∑ i ∈ d.part j, f (d.v i)
def P (j : Fin 5) (n : ℕ) := d.test j (· ^ n)

theorem test_refl (j : Fin 5) (f : ℂ → ℂ) : d.test (refl j) f = d.test j f := by
  have inj : Function.Injective refl := by decide
  symm
  exact Finset.sum_equiv d.π (fun i => by simp [part,d.move,inj.eq_iff])
    (fun i _ => by rw [d.stable])

theorem split (f : ℂ → ℂ) :
    ∑ i, f (t i) = d.test 0 f + d.test 1 (fun x => f (x*w)) +
      d.test 2 (fun x => f (x*w^2)) + d.test 2 (fun x => f (x*w^3)) +
      d.test 1 (fun x => f (x*w^4)) := by
  have eq : ∑ i, f (t i) = ∑ j : Fin 5, d.test j (fun x => f (x*w^j.val)) := by
    rw [← Finset.sum_fiberwise Finset.univ d.r]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
    rw [d.decomp i,(Finset.mem_filter.mp hi).2]
  have h4 : d.test 4 = d.test 1 := funext (d.test_refl 1)
  have h3 : d.test 3 = d.test 2 := funext (d.test_refl 2)
  rw [eq]
  norm_num [Fin.sum_univ_succ,h4,h3]
  ring

theorem total (card : Fintype.card L = 10) :
    (d.part 0).card + 2*(d.part 1).card + 2*(d.part 2).card = 10 := by
  have h := d.split (fun _ => 1)
  simp [test, card] at h
  exact_mod_cast (show ((d.part 0).card : ℂ) + 2*(d.part 1).card + 2*(d.part 2).card = 10
    by linear_combination -h)

theorem moment (n : ℕ) :
    ∑ i, t i ^ n = d.P 0 n + d.P 1 n * (w^n + w^(4*n)) + d.P 2 n * (w^(2*n) + w^(3*n)) := by
  rw [d.split (· ^ n)]
  simp only [test,P,mul_pow,← pow_mul,← Finset.sum_mul]
  ring

theorem fixP (j : Fin 5) (n : ℕ) : d.σ (d.P j n) = d.P j n := by
  simp [P,test,d.fixed]

private theorem separate (conjugate : d.σ (φ : ℂ) = 1 - (φ : ℂ))
    (n : ℕ) (a b : Fin 5) (k : ℤ)
    (eq : d.P 0 n + d.P a n * ((φ : ℂ)-1) + d.P b n * (-(φ : ℂ)) =
      k*(2*(φ : ℂ)-1)) :
    2*d.P 0 n = d.P a n + d.P b n ∧ d.P a n - d.P b n = 2*k := by
  have q := congrArg d.σ eq
  simp only [map_add,map_mul,map_neg,map_sub,map_one,map_intCast,map_ofNat,d.fixP,conjugate] at q
  constructor
  · linear_combination eq + q
  · apply mul_left_cancel₀ radical_ne
    linear_combination eq - q

structure Moments : Prop where
  c1 : 2*d.P 0 1 = d.P 1 1 + d.P 2 1
  c2 : 2*d.P 0 2 = d.P 1 2 + d.P 2 2
  c3 : 2*d.P 0 3 = d.P 1 3 + d.P 2 3
  d1 : d.P 1 1 - d.P 2 1 = -2
  d2 : d.P 1 2 - d.P 2 2 = -2
  d3 : d.P 1 3 - d.P 2 3 = 4

theorem moments (prim : IsPrimitiveRoot w 5) (pw : w + w^4 = (φ : ℂ)-1)
    (one : ∑ i, t i = -(2*(φ : ℂ)-1)) (two : ∑ i, t i^2 = 2*(φ : ℂ)-1)
    (three : ∑ i, t i^3 = -2*(2*(φ : ℂ)-1)) : d.Moments := by
  have other : w^2+w^3 = -(φ : ℂ) := by
    have eq := prim.geom_sum_eq_zero (by decide)
    norm_num [Finset.sum_range_succ] at eq
    linear_combination eq - pw
  have conj : d.σ (φ : ℂ) = 1 - (φ : ℂ) := by
    have h := congrArg d.σ pw
    rw [map_add,map_sub,map_one,map_pow,d.square,← pow_mul,
        pow_eq_pow_of_modEq (by decide : 2*4 ≡ 3 [MOD 5]) prim.pow_eq_one,other] at h
    linear_combination -h
  have m1 := d.separate conj 1 1 2 (-1) (by
    have h := d.moment 1
    simp only [pow_one,Nat.mul_one,pw,other,one] at h
    simpa using h.symm)
  have m2 := d.separate conj 2 2 1 1 (by
    have h := d.moment 2
    rw [two, pow_eq_pow_of_modEq (by decide : 4*2 ≡ 3 [MOD 5]) prim.pow_eq_one,other,
        pow_eq_pow_of_modEq (by decide : 3*2 ≡ 1 [MOD 5]) prim.pow_eq_one,pow_one,
        add_comm (w^(2*2)) w,show 2*2=4 from rfl,pw] at h
    simp only [Int.cast_one]
    linear_combination -h)
  have m3 := d.separate conj 3 2 1 (-2) (by
    have h := d.moment 3
    rw [three, pow_eq_pow_of_modEq (by decide : 4*3 ≡ 2 [MOD 5]) prim.pow_eq_one,
      add_comm (w^3) (w^2),other,pow_eq_pow_of_modEq (by decide : 2*3 ≡ 1 [MOD 5]) prim.pow_eq_one,
      pow_eq_pow_of_modEq (by decide : 3*3 ≡ 4 [MOD 5]) prim.pow_eq_one,pow_one,pw] at h
    simp only [Int.cast_neg,Int.cast_ofNat]
    linear_combination -h)
  norm_num at m1 m2 m3
  exact ⟨m1.1,m2.1.trans (add_comm _ _),m3.1.trans (add_comm _ _),m1.2,
    by linear_combination -m2.2, by linear_combination -m3.2⟩

end Layer
end CatLib.MoritaClassification.Palcoux.Last
