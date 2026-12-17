/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Census
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Twist support of the two rational characters

The βγ cross term is nonpositive away from the primary labels. The
braid relation forces its support to have twist one. Apply descent
to the γ indicator and its algebraic conjugate to see that every
label with nonzero γ has twist of five-power order.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

variable {L : Type*} [Fintype L]

omit [Fintype L] in
theorem weighted (s : Finset L) (w : L → ℤ) (t : L → ℂ)
    (nonneg : ∀ i ∈ s, 0 ≤ w i) (norm : ∀ i, ‖t i‖ = 1)
    (h : ∑ i ∈ s, (w i : ℂ) * (1 - t i) = 0) (i : L) (hi : i ∈ s) (hw : w i ≠ 0) :
    t i = 1 := by
  have e := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    Complex.sub_re,Complex.one_re,zero_mul,sub_zero,Complex.zero_re] at e
  have pos (j) (hj : j ∈ s) : 0 ≤ (w j : ℝ) * (1 - (t j).re) :=
    mul_nonneg (by exact_mod_cast nonneg j hj)
      (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (norm j)))
  have r := (Finset.sum_eq_zero_iff_of_nonneg pos).mp e i hi
  have re : (t i).re = 1 := (sub_eq_zero.mp
    ((mul_eq_zero.mp r).resolve_left (Int.cast_ne_zero.mpr hw))).symm
  have im := Complex.abs_re_eq_norm.mp (show |(t i).re| = ‖t i‖ by rw [re,norm,abs_one])
  exact Complex.ext re im

namespace Modal
variable (d : Modal L)

theorem rational_braid (j k : Fin 4) (a b : ℕ) (v w : L → ℤ)
    (vj : ∀ i, a * d.S i (d.pick j) = (v i : ℂ))
    (wk : ∀ i, b * d.S i (d.pick k) = (w i : ℂ)) :
    ∑ i, (v i : ℂ) * w i * d.t i = (v (d.pick k) : ℂ) * b := by
  have e := d.braid (d.pick j) (d.pick k)
  rw [d.t_pick,d.t_pick,one_mul,mul_one,d.symm] at e
  have e' := congrArg conj (congrArg ((a : ℂ) * b * ·) e)
  simp only [Finset.mul_sum,map_sum] at e'
  calc
    _ = ∑ i, conj ((a : ℂ) * b * (d.S (d.pick j) i * (d.t i)⁻¹ * d.S i (d.pick k))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [d.symm (d.pick j),← d.t_conj,show (a : ℂ) * b * (d.S i (d.pick j) *
          conj (d.t i) * d.S i (d.pick k)) = (a * d.S i (d.pick j)) * (b * d.S i (d.pick k)) *
          conj (d.t i) by ring,vj,wk,map_mul,map_mul,map_intCast,map_intCast,starRingEnd_self_apply]
    _ = _ := by rw [e',mul_right_comm,vj,map_mul,map_intCast,map_natCast]

theorem cross_twist : ∑ i, (d.beta i : ℂ) * d.gamma i * d.t i = 0 := by
  rw [d.rational_braid 2 3 4 5 d.beta d.gamma d.col2 d.col3,d.beta_pick d.uq]
  norm_num [Data.primBeta]

theorem beta_twist : ∑ i, (d.beta i : ℂ) * d.beta i * d.t i = 12 := by
  rw [d.rational_braid 2 2 4 4 d.beta d.beta d.col2 d.col2,d.beta_pick d.uq]
  norm_num [Data.primBeta]

theorem gamma_twist : ∑ i, (d.gamma i : ℂ) * d.gamma i * d.t i = 15 := by
  rw [d.rational_braid 3 3 5 5 d.gamma d.gamma d.col3 d.col3,d.gamma_pick d.uq]
  norm_num [Data.primGamma]

theorem common (i : L) (ne : d.beta i * d.gamma i ≠ 0) : d.t i = 1 := by
  by_cases hi : i ∈ d.extra
  · have e : ∑ j, (-(d.beta j * d.gamma j : ℤ) : ℂ) * (1 - d.t j) = 0 := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,neg_mul,Finset.sum_neg_distrib]
      have e := congrArg (fun z : ℤ => (z : ℂ)) d.beta_gamma
      simp only [Int.cast_zero,Int.cast_sum] at e
      simp only [Int.cast_mul] at e ⊢
      rw [d.cross_twist,e]
      norm_num
    rw [d.split] at e
    simp only [d.t_pick,sub_self,mul_zero,Finset.sum_const_zero,zero_add] at e
    refine weighted d.extra (fun j => -(d.beta j * d.gamma j)) d.t
      (fun j hj => neg_nonneg.mpr (d.cross_nonpos hj)) d.t_norm ?_ i hi (neg_ne_zero.mpr ne)
    simpa only [Int.cast_neg] using e
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ((not_not.mp fun hn => hi
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hn⟩)))
    exact d.t_pick j

theorem q_gamma : ∑ i, d.q i * (d.gamma i : ℂ) = 0 := by
  have eq := d.orth (d.pick 0) (d.pick 3)
  rw [ite_eq_right (by exact fun h => absurd (d.pick_injective h) (by decide))] at eq
  simp only [d.q0 _ d.uq,d.q_real] at eq
  simp only [← d.col3,mul_left_comm (d.q _) (5 : ℂ),← Finset.mul_sum,eq,mul_zero]

theorem gamma_power (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (cop : k.Coprime 5)
    (period : ∀ i, d.t i ^ (n*k) = 1) (a : ℕ) :
    ∑ i, d.q i * (d.gamma i : ℂ) * d.t i ^ (n*a) = 0 := by
  by_cases ha : a = 0
  · simp [ha,d.q_gamma]
  apply d.descent _ k (mul_pos hn (Nat.pos_of_ne_zero ha)) hk cop
  intro b _
  have h (i) : d.t i ^ (n*a*k*b) = 1 := by
    rw [show n*a*k*b = n*k*(a*b) by ring,pow_mul,period,one_pow]
  simp only [h,mul_one,d.q_gamma]

private theorem automorphism_power (σ : ℂ ≃+* ℂ) :
    ∃ a : ℕ, ∀ i, σ (d.t i ^ a) = d.t i := by
  obtain ⟨n,hn,h⟩ := d.finite
  let : NeZero n := ⟨hn.ne'⟩
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have prim : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨a,_,ha⟩ := prim.eq_pow_of_pow_eq_one (show (σ.symm z)^n = 1 by
    rw [← map_pow,prim.pow_eq_one,map_one])
  refine ⟨a,fun i => ?_⟩
  obtain ⟨b,_,hb⟩ := prim.eq_pow_of_pow_eq_one (h i)
  rw [← hb,pow_right_comm,ha,map_pow,σ.apply_symm_apply]

theorem gamma_power' (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (cop : k.Coprime 5)
    (period : ∀ i, d.t i ^ (n*k) = 1) :
    ∑ i, d.S i (d.pick 1) * (d.gamma i : ℂ) * d.t i ^ n = 0 := by
  obtain ⟨σ,s⟩ := conjugate_phi
  obtain ⟨a,h⟩ := d.automorphism_power σ
  have e (i) : σ (d.q i) = d.S i (d.pick 1) := by
    apply mul_left_cancel₀ (by norm_num : (60 : ℂ) ≠ 0)
    rw [← map_ofNat σ 60,← map_mul,d.q_eq,map_add,map_intCast,map_mul,map_intCast,map_sub,
      map_mul,map_ofNat,s,map_one,map_ofNat,d.col1]
    ring
  have v := congrArg σ (d.gamma_power n k hn hk cop period a)
  simp only [map_sum,map_mul,e,map_intCast,pow_mul' _ n a,map_pow,h,map_zero] at v
  exact v

theorem gamma_sum (i : L) :
    d.q i + d.S i (d.pick 1) = (d.m i : ℂ) - (d.beta i : ℂ) / 2 - (d.gamma i : ℂ) / 5 := by
  have e := d.m_sum i
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at e
  norm_num [weights,d.q0 _ d.uq] at e
  linear_combination e - (1/2) * d.col2 i - (1/5) * d.col3 i

theorem gamma_support :
    ∃ e : ℕ, ∀ i, d.gamma i ≠ 0 → d.t i ^ 5^e = 1 := by
  obtain ⟨n,hn,h⟩ := d.finite
  let e := n.factorization 5
  let k := n / 5^e
  have main (hk : 0 < k) (cop : k.Coprime 5) (period : ∀ i, d.t i ^ (5^e*k) = 1) :
      ∑ i, (d.gamma i : ℂ)^2 * (1 - d.t i ^ 5^e) = 0 := by
    have zero (i : L) : (d.gamma i : ℂ)^2 * (1 - d.t i ^ 5^e) =
        -5 * (((d.q i * (d.gamma i : ℂ) * (1 - d.t i ^ 5^e)) +
          (d.S i (d.pick 1) * (d.gamma i : ℂ) * (1 - d.t i ^ 5^e)))) := by
      by_cases m : d.m i = 0
      · by_cases b : d.beta i * d.gamma i = 0
        · rcases mul_eq_zero.mp b with b|b
          · rw [← add_mul,← add_mul,d.gamma_sum,m,b]
            push_cast
            ring
          · simp [b]
        · simp [d.common i b]
      · simp [d.fixed_t i m]
    have hq := d.gamma_power (5^e) k (by positivity) hk cop period 1
    rw [mul_one] at hq
    have hq' := d.gamma_power' (5^e) k (by positivity) hk cop period
    have v := d.orth (d.pick 1) (d.pick 3)
    have real (i) : conj (d.S i (d.pick 1)) = d.S i (d.pick 1) := by
      have u := congrArg conj (d.col1 i)
      rw [map_mul,map_ofNat,map_sub,map_intCast,map_mul,map_intCast,map_sub,map_mul,map_ofNat,
        Complex.conj_ofReal,map_one,← d.col1] at u
      exact mul_left_cancel₀ (by norm_num : (60 : ℂ) ≠ 0) u
    have vp : ∑ i, d.S i (d.pick 1) * (d.gamma i : ℂ) = 0 := by
      simp only [← d.col3,mul_left_comm (d.S _ (d.pick 1)) (5 : ℂ),← Finset.mul_sum]
      simp only [real,d.pick_injective.eq_iff] at v
      norm_num at v
      rw [v,mul_zero]
    simp only [zero,← Finset.mul_sum,mul_sub,mul_one,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,d.q_gamma,vp,hq,hq']
    ring
  have h1 := main (Nat.ordCompl_pos 5 hn.ne') (Nat.coprime_ordCompl (by decide : Nat.Prime 5) hn.ne').symm
    (by unfold k e; rw [Nat.ordProj_mul_ordCompl_eq_self]; exact h)
  refine ⟨e,fun i hi => weighted Finset.univ (fun j => d.gamma j ^ 2) (fun j => d.t j ^ 5^e)
    (fun _ _ => sq_nonneg _) (fun j => by rw [norm_pow,d.t_norm,one_pow]) ?_ i
    (Finset.mem_univ _) (pow_ne_zero _ hi)⟩
  simpa only [Int.cast_pow] using h1

end Modal
end Palcoux
end CatLib.MoritaClassification
