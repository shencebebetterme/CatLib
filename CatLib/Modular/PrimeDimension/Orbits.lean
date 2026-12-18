/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:07:54 +08:00
-/
module

public import CatLib.NumberTheory.TraceGap
public import CatLib.NumberTheory.SquareOrbit

/-! # Galois orbits in prime global dimension -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {I : Type*} [Fintype I] {p : ℕ}

/-- The part of the modular data used by the prime dimension argument.
Here w records the squared dimensions and c is a cube root of the charge. -/
structure PrimeData (I : Type*) [Fintype I] (p : ℕ) where
  prime : p.Prime
  u : I
  w : I → ℝ
  t : I → ℂ
  c : ℂ
  u_weight : w u = 1
  u_twist : t u = 1
  weight : ∀ i, 0 < w i
  integral : ∀ i, IsIntegral ℤ (w i : ℂ)
  total : ∑ i, w i = p
  period : ∃ n : ℕ, ∀ i, t i ^ (p^n) = 1
  torsion : IsOfFinOrder c
  gauss : (∑ i, (w i : ℂ)*t i)^2 = p * c^6
  perm : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm I
  weight_perm : ∀ σ i, σ (w i : ℂ) = (w (perm σ i) : ℂ)
  twist_perm : ∀ σ i, σ (σ (t i / c)) = t (perm σ i) / c

namespace PrimeData

variable (D : PrimeData I p)

def other := Finset.univ.filter fun i => D.w i ≠ 1
def ones := Finset.univ.filter fun i => D.w i = 1

theorem mem_other (i : I) : i ∈ D.other ↔ D.w i ≠ 1 := by simp [other]
theorem mem_ones (i : I) : i ∈ D.ones ↔ D.w i = 1 := by simp [ones]

theorem invariant (σ : ℂ ≃ₐ[ℚ] ℂ) (i : I) : D.w (D.perm σ i) = 1 ↔ D.w i = 1 := by
  rw [← Complex.ofReal_inj,← D.weight_perm,Complex.ofReal_one,map_eq_one_iff σ σ.injective,
    ← Complex.ofReal_one,Complex.ofReal_inj]

theorem split : D.ones.card + D.other.card = Fintype.card I :=
  by unfold ones other; rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]

theorem mass : (D.ones.card:ℝ) + ∑ i ∈ D.other, D.w i = p := by
  have e := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => D.w i = 1) D.w
  rw [← D.total,← e]
  congr 1
  change (D.ones.card:ℝ) = ∑ i ∈ D.ones, D.w i
  rw [Finset.sum_congr rfl (show ∀ i ∈ D.ones, D.w i = (fun _ => (1:ℝ)) i from
    fun i hi => (D.mem_ones i).mp hi)]
  simp

theorem gap (h : D.other.Nonempty) : 11*D.ones.card + 15*D.other.card < 11*p := by
  have g := stable_trace_gap D.w h (fun i _ => D.weight i) (fun i hi => (D.mem_other i).mp hi)
    (fun i _ => D.integral i) (fun σ => ⟨D.perm σ,fun i => by
      rw [D.mem_other,D.mem_other,ne_eq,ne_eq,D.invariant],D.weight_perm σ⟩)
  have b : 11*(D.ones.card:ℝ)+15*D.other.card < 11*p := by linarith [D.mass]
  exact_mod_cast b

include D in
theorem rank : Fintype.card I ≤ p := by
  by_cases h : D.other.Nonempty
  · have := D.gap h
    have := D.split
    omega
  have emp := Finset.not_nonempty_iff_eq_empty.mp h
  have e := D.mass
  rw [emp,Finset.sum_empty,add_zero] at e
  rw [← D.split,emp,Finset.card_empty,add_zero]
  exact_mod_cast e.le

theorem c_ne : D.c ≠ 0 := D.torsion.isUnit.ne_zero

def normalized (i : I) := (D.t i / D.c)^24

theorem normalized_perm (σ : ℂ ≃ₐ[ℚ] ℂ) (i : I) :
    D.normalized (D.perm σ i) = σ (σ (D.normalized i)) := by
  rw [normalized,normalized,map_pow,map_pow,D.twist_perm]

theorem normalized_power (i : I) : ∃ n : ℕ, D.normalized i ^ (p^n) = 1 := by
  obtain ⟨n,h⟩ := D.period
  have fix (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (σ (D.c^(p^n))) = D.c^(p^n) := by
    have e := congrArg (· ^ (p^n)) (D.twist_perm σ i)
    rw [← map_pow,← map_pow,div_pow,div_pow,h,h,one_div,map_inv₀,map_inv₀,
      inv_inj] at e
    exact e
  exact ⟨n,by rw [normalized,← pow_mul,mul_comm,pow_mul,div_pow,h,one_div,inv_pow,
    pow_twenty_four_of_squared_fixed (D.torsion.pow) fix,inv_one]⟩

theorem orbit [Fact (5 ≤ p)] (i : I) (ne : D.normalized i ≠ 1)
    (s : Finset I) (mem : ∀ σ, D.perm σ i ∈ s) :
    D.normalized i ^ p = 1 ∧ p ≤ 2*s.card+1 := by
  obtain ⟨n,h⟩ := D.normalized_power i
  have le : Fintype.card s ≤ p := by simpa using s.card_le_univ.trans D.rank
  simpa using prime_orbit D.prime (Fact.out : 5 ≤ p) ne h (fun j : s => D.normalized j)
    (fun σ => ⟨⟨_,mem σ⟩,D.normalized_perm σ i⟩) le

end PrimeData

end CatLib.Codegree
