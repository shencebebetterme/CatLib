/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:02:09 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Estimates
public import CatLib.NumberTheory.SmallHouse.Lattice.SearchResult

/-! # Identifying the two surviving coordinate vectors -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

def third := ζ^140
theorem prim3 : IsPrimitiveRoot third 3 := prim.pow (by decide) (by decide)

private def block (s : Bool) (i : Fin 3) (j : Fin 2) : ℤ :=
  if s then
    if i = 2 then (if j = 1 then 1 else 0) else (if j = 0 then -1 else 0)
  else if i = 0 then 0 else -1

private theorem blocks : ∀ s (p : Fin 3 × Fin 2 × Fin 4),
    candidate s (splitIndex.symm p) = block s p.1 p.2.1 := by decide +kernel

theorem thirds : third + third^2 = -1 := by
  have e := prim3.geom_sum_eq_zero (by decide)
  rw [sum_range_succ,sum_range_succ,sum_range_one,pow_one] at e
  linear_combination e

theorem sevenths : 1 + seventh + seventh^2 + seventh^3 + seventh^4 + seventh^5 + seventh^6 = 0 := by
  have e := prim7.geom_sum_eq_zero (by decide)
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_one,pow_one] at e
  exact e

private theorem fifths : ∑ j : Fin 4, (ζ^84)^(j.val+1) = -1 := by
  have p : IsPrimitiveRoot (ζ^84) 5 := prim.pow (by decide) (by decide)
  have e := p.geom_sum_eq_zero (by decide)
  rw [sum_range,Fin.sum_univ_succ] at e
  simpa using (eq_neg_of_add_eq_zero_right e)

private theorem form (s : Bool) : value s (candidate s) =
    tracePair (∑ i : Fin 3, ∑ j : Fin 2,
      -(block s i j:ℂ) * seventh^(i.val+1) * phase s * third^(j.val+1)) := by
  have tr (f : Index → ℂ) : ∑ i, tracePair (f i) = tracePair (∑ i, f i) := by
    simp only [tracePair,sum_add_distrib,map_sum]
  have c (z : ℤ) (u : ℂ) : (z:ℂ)*tracePair u = tracePair (z*u) := by
    simp only [tracePair,map_mul,map_intCast,mul_add]
  rw [value]
  simp_rw [c]
  rw [tr,← splitIndex.symm.sum_comp]
  congr 1
  simp only [Fintype.sum_prod_type,blocks,expIndex,Equiv.apply_symm_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  calc
    _ = ((block s i j:ℂ) * seventh^(i.val+1) * phase s * third^(j.val+1)) *
        ∑ l : Fin 4, (ζ^84)^(l.val+1) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      simp only [phase,seventh,third,pow_add,pow_mul]
      ring
    _ = _ := by rw [fifths]; ring

private theorem inv7 (i j : ℕ) (e : i+j = 7) : conj (seventh^i) = seventh^j := by
  rw [← Complex.inv_eq_conj (by rw [norm_pow,
    Complex.norm_eq_one_of_pow_eq_one prim7.pow_eq_one (by decide),one_pow])]
  exact (eq_inv_of_mul_eq_one_right (by rw [← pow_add,e,prim7.pow_eq_one])).symm

theorem value_zero : value false (candidate false) = 1 + seventh + conj seventh := by
  have e : (∑ i : Fin 3, ∑ j : Fin 2,
      -(block false i j:ℂ) * seventh^(i.val+1) * phase false * third^(j.val+1)) =
      -(seventh^2+seventh^3) := by
    norm_num [Fin.sum_univ_three,Fin.sum_univ_two,block,phase]
    linear_combination (seventh^2+seventh^3)*thirds
  have t := inv7 1 6 rfl
  rw [pow_one] at t
  rw [form,e,tracePair,map_neg,map_add,inv7 2 5 rfl,inv7 3 4 rfl,t]
  linear_combination -sevenths

theorem value_one : value true (candidate true) =
    Complex.I * (third^2 - (seventh+seventh^2+seventh^4)) := by
  have e : (∑ i : Fin 3, ∑ j : Fin 2,
      -(block true i j:ℂ) * seventh^(i.val+1) * phase true * third^(j.val+1)) =
      Complex.I*(third*(seventh+seventh^2)-third^2*seventh^3) := by
    norm_num [Fin.sum_univ_three,Fin.sum_univ_two,block,true_phase]
    ring
  have t := inv7 1 6 rfl
  rw [pow_one] at t
  have p : conj third = third^2 := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one prim3.pow_eq_one (by decide))]
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact prim3.pow_eq_one)).symm
  have p' : conj (third^2) = third := by rw [← p,starRingEnd_self_apply]
  rw [form,e,tracePair,map_mul,Complex.conj_I,map_sub,map_mul,map_mul,map_add,p',p,
    inv7 2 5 rfl,inv7 3 4 rfl,t]
  linear_combination Complex.I*(seventh+seventh^2+seventh^4)*thirds - Complex.I*third^2*sevenths


theorem quartic : (value true (candidate true)^2)^2 - 5*value true (candidate true)^2 + 1 = 0 := by
  let t := seventh+seventh^2+seventh^4
  let u := third^2
  have q : t^2 + t + 2 = 0 := by
    unfold t
    linear_combination (seventh^2-seventh+2)*sevenths
  have p : u^2 + u + 1 = 0 := by
    unfold u
    rw [← pow_mul,show 2*2 = 3+1 by decide,pow_succ,prim3.pow_eq_one,one_mul,thirds]
    norm_num
  rw [value_one,mul_pow,Complex.I_sq]
  change (-1*(u-t)^2)^2-5*(-1*(u-t)^2)+1 = 0
  linear_combination (6*t^2-4*t*u+4*t+u^2-u+5)*p + (t^2-4*t*u-t-2*u-2)*q

theorem values {d : ℝ} (lo : 2 < d) (s : Bool) (eq : (d:ℂ) = value s (candidate s)) :
    Exceptional d := by
  cases s
  · have e : seventh.re = Real.cos (2*Real.pi/7) := by
      rw [seventh,ζ,Harmonic.vertex,← Complex.exp_nat_mul]
      rw [show (↑(60:ℕ) : ℂ)*(2*Real.pi*Complex.I/(↑(420:ℕ):ℂ)) =
        ((2*Real.pi/7:ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_ofReal_mul_I_re]
    rw [value_zero] at eq
    have r := congrArg Complex.re eq
    rw [Complex.ofReal_re,Complex.add_re,Complex.add_re,Complex.one_re,Complex.conj_re,e] at r
    exact .inr (by linarith)
  have h := quartic
  rw [← eq] at h
  have r : (d^2)^2-5*d^2+1 = 0 := by exact_mod_cast h
  have root : Real.sqrt 21 = 2*d^2-5 := by
    rw [show (21:ℝ) = (2*d^2-5)^2 by linarith,Real.sqrt_sq (by nlinarith)]
  rw [show (21:ℝ) = 7*3 by norm_num,Real.sqrt_mul (by norm_num)] at root
  left
  left
  apply (sq_eq_sq₀ (by linarith) (by positivity)).mp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num),Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem classify {d : ℝ} (small : Small (d:ℂ)) (lo : 2 < d) (hx : (d:ℂ) ∈ R 420)
    (h5 : (d:ℂ)^2 ≠ 5) : Exceptional d := by
  obtain ⟨s,a,e⟩ := coordinates small hx
  have h : Small (value s a) := e ▸ small
  have lt := gram_lt s a h (e ▸ hx) (e ▸ h5)
  have pos : 2 < (value s a).re := by rw [← e,Complex.ofReal_re]; exact lo
  have eq := candidate_eq lt h pos (checked s a lt)
  rw [eq] at e
  exact values lo s e

end CatLib.CyclotomicMean.Lattice
