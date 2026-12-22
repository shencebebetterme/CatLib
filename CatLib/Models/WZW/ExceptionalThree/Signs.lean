/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:52:44 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Phases
public import CatLib.NumberTheory.CyclotomicProjection

/-! # The signs allowed by the ribbon trace at G₂ level three -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

theorem third_sum : ω^2 + ω + 1 = 0 := by
  have e := primitive_three.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,pow_zero,pow_one] at e
  linear_combination e

theorem seven_sum : ζ^6 + ζ^5 + ζ^4 + ζ^3 + ζ^2 + ζ + 1 = 0 := by
  have e := primitive_seven.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,pow_zero,pow_one] at e
  linear_combination e

theorem shift :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ ω = ω ∧ σ (δ:ℂ) = δ ∧ σ ζ = ζ^2 := by
  obtain ⟨τ,h⟩ := CyclotomicProjection.power_automorphism (by decide : 0<21)
    (by decide : Nat.Coprime 21 4)
  have a : τ ω = ω := by
    rw [h ω (by rw [show 21 = 3*7 from rfl,pow_mul,primitive_three.pow_eq_one,one_pow]),
      show 4 = 3+1 from rfl, pow_succ,primitive_three.pow_eq_one,one_mul]
  have b : τ ζ = ζ^4 := by
    rw [h ζ (by rw [show 21 = 7*3 from rfl,pow_mul,primitive_seven.pow_eq_one,one_pow])]
  refine ⟨τ.trans τ,by simp [a],?_,?_⟩
  · have c : (δ:ℂ)^2 = 3+3*δ := by exact_mod_cast quadratic
    have t := congrArg τ c
    simp only [map_pow,map_add,map_mul,map_ofNat] at t
    have d : (τ (δ:ℂ)-δ)*(τ (δ:ℂ)+δ-3) = 0 := by linear_combination t - c
    rw [AlgEquiv.trans_apply]
    rcases mul_eq_zero.mp d with d|d
    · rw [sub_eq_zero.mp d,sub_eq_zero.mp d]
    · have u : τ (δ:ℂ) = 3-δ := by linear_combination d
      rw [u,map_sub,map_ofNat,u]
      ring
  · rw [AlgEquiv.trans_apply,b,map_pow,b,← pow_mul,show 4*4 = 7*2+2 from rfl,
      pow_add,pow_mul,primitive_seven.pow_eq_one,one_pow,one_mul]

def Sign (x : ℂ) := x = 1 ∨ x = -1

theorem Sign.fixed {x : ℂ} (e : Sign x) (σ : ℂ ≃ₐ[ℚ] ℂ) : σ x = x := by
  rcases e with rfl|rfl <;> simp

theorem Sign.star {x : ℂ} (e : Sign x) : conj x = x := by
  rcases e with rfl|rfl <;> simp

theorem uniform {x y z : ℂ} (a : Sign x) (b : Sign y) (c : Sign z)
    (h : x*ζ+y*ζ^2+z*ζ^4 = x*ζ^2+y*ζ^4+z*ζ) : x = y ∧ y = z := by
  have p : ζ ≠ ζ^2 := by
    intro h'
    have v := primitive_seven.pow_inj (by decide : 1<7) (by decide : 2<7) ((pow_one ζ).trans h')
    contradiction
  have q : ζ ≠ ζ^4 := by
    intro h'
    have v := primitive_seven.pow_inj (by decide : 1<7) (by decide : 4<7) ((pow_one ζ).trans h')
    contradiction
  have r : ζ^2 ≠ ζ^4 := fun e => absurd (primitive_seven.pow_inj (by decide : 2<7)
    (by decide : 4<7) e) (by decide)
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl
  · exact ⟨rfl,rfl⟩
  · exfalso; apply q; linear_combination h/2
  · exfalso; apply r; linear_combination -h/2
  · exfalso; apply p; linear_combination h/2
  · exfalso; apply p; linear_combination -h/2
  · exfalso; apply r; linear_combination h/2
  · exfalso; apply q; linear_combination -h/2
  · exact ⟨rfl,rfl⟩

theorem uniform_trace {a b c x y z : ℂ} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (hx : Sign x) (hy : Sign y) (hz : Sign z)
    (h : a + (1+δ:ℂ)*b + (2+δ:ℂ)*c*ω + (δ:ℂ)*(x*ζ+y*ζ^2+z*ζ^4) = 1+δ) :
    x = y ∧ y = z := by
  obtain ⟨σ,w,d,v⟩ := shift
  have t := congrArg σ h
  have v₂ : σ (ζ^2) = ζ^4 := by rw [map_pow,v,←pow_mul]
  have v₄ : σ (ζ^4) = ζ := by
    rw [map_pow,v,←pow_mul,show 2*4=7+1 from rfl,pow_succ,primitive_seven.pow_eq_one,one_mul]
  simp only [map_add,map_mul,map_one,map_ofNat,ha.fixed σ,hb.fixed σ,hc.fixed σ,
    hx.fixed σ,hy.fixed σ,hz.fixed σ,w,d,v,v₂,v₄] at t
  apply uniform hx hy hz
  apply mul_left_cancel₀ (show (δ:ℂ) ≠ 0 by exact_mod_cast (show δ ≠ 0 by unfold δ; positivity))
  linear_combination h-t

theorem conjugate_sum :
    conj (ζ+ζ^2+ζ^4) = -1-(ζ+ζ^2+ζ^4) := by
  have u := Complex.norm_eq_one_of_pow_eq_one primitive_seven.pow_eq_one (by decide)
  have e : conj ζ = ζ^6 := by
    rw [← Complex.inv_eq_conj u,inv_eq_of_mul_eq_one_right]
    simpa only [←pow_succ'] using primitive_seven.pow_eq_one
  have f : conj (ζ^2) = ζ^5 := by
    rw [map_pow,e,←pow_mul,show 6*2=7+5 from rfl,pow_add,primitive_seven.pow_eq_one,one_mul]
  have g : conj (ζ^4) = ζ^3 := by
    rw [map_pow,e,←pow_mul,show 6*4=7*3+3 from rfl,pow_add,pow_mul,
      primitive_seven.pow_eq_one,one_pow,one_mul]
  rw [map_add,map_add,e,f,g]
  linear_combination seven_sum

theorem trace_signs {a b c x y z : ℂ} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (hx : Sign x) (hy : Sign y) (hz : Sign z)
    (h : a + (1+δ:ℂ)*b + (2+δ:ℂ)*c*ω + (δ:ℂ)*(x*ζ+y*ζ^2+z*ζ^4) = 1+δ) :
    b = 1 ∧ c = a ∧ x = -a ∧ y = -a ∧ z = -a := by
  obtain ⟨rfl,rfl⟩ := uniform_trace ha hb hc hx hy hz h
  have e : conj ω = -1-ω := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one primitive_three.pow_eq_one
      (by decide))]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -third_sum
  rw [←mul_add,←mul_add] at h
  have g := congrArg (conj : ℂ → ℂ) h
  simp only [map_add,map_mul,map_one,map_ofNat,ha.star,hb.star,hc.star,hx.star,e,
    Complex.conj_ofReal] at g
  have eq : 2*a + 2*(1+δ:ℂ)*b - (2+δ:ℂ)*c - (δ:ℂ)*x = 2*(1+δ) := by
    have s := conjugate_sum
    rw [map_add, map_add] at s
    linear_combination h+g - δ*x*s
  have pos : 3 < δ := by unfold δ; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21),Real.sqrt_nonneg 21]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hx with rfl|rfl <;> try (solve | norm_num)
  all_goals
    exfalso
    have r := congrArg Complex.re eq
    norm_num [Complex.mul_re,Complex.mul_im] at r
    linarith

end CatLib.WZW.ExceptionalThree
