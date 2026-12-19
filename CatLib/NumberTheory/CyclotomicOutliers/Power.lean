/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:59:05 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.Reconstruction
public import CatLib.NumberTheory.CyclotomicRelations

/-! # Power estimates for cyclotomic integers with few outliers -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 850000
variable {N M : ℕ} {x z : ℂ}
set_option backward.isDefEq.respectTransparency false
theorem Sample.reconstruct (A : Sample N) {ι : Type*}
    (s : Finset ι) (v : ι → ℂ) (c : ι → ℕ) (root : ∀ i, v i ^ N = 1)
    (hz : z ∈ R N) (prim : IsPrimitiveRoot z M) (hm : 0 < M)
    {r : ℕ} (hr : 0 < r) (mass : ∑ i ∈ s, c i ≤ r)
    (small : ∀ p : ℕ, p.Prime → p ≤ r → p ∣ M)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∑ i ∈ A.fixing z, ‖A.g i (∑ j ∈ s, c j * v j)‖ ≤ (A.fixing z).card * b) :
    ‖∑ i ∈ s, c i * v i‖ ≤ s.card * (b+1) := by
  let q := fun i => v i ^ M
  have maps : ∀ i ∈ s, q i ∈ s.image q := fun i hi => mem_image_of_mem q hi
  rw [← sum_fiberwise_of_maps_to maps (fun i => c i * v i)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => b+1) ?_).trans ?_)
  · intro w hw
    obtain ⟨l,_,rfl⟩ := mem_image.mp hw
    exact A.fiber_bound s v c root hz prim hm hr mass small h l
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)

theorem power_estimate {L K : ℕ} (short : Short L x) {b B : ℝ}
    (hb : 0 ≤ b) (hB : 0 ≤ B) (bound : ∀ σ : Aut, ‖σ x‖ ≤ B)
    (few : (outliers b x).card ≤ K) (d : ℕ)
    (large : (K:ℝ) * (L^d+1).factorial * B^d < (orbit x).card) :
    ‖x‖^d ≤ ((d:ℝ)+1)^L * (b^d+1+1) := by
  obtain ⟨ι,fi,u,le,root,rfl⟩ := short
  let r := L^d+1
  let M := r.factorial
  have hm : 0 < M := Nat.factorial_pos _
  let N := M * ∏ i, orderOf (u i)
  have pos : 0 < N := Nat.mul_pos hm (prod_pos fun i _ => (root i).orderOf_pos)
  have order (i) : u i ^ N = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _)
  obtain ⟨A⟩ := sample pos
  let z := Complex.exp (2*Real.pi*Complex.I/M)
  have prim : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M hm.ne'
  have hz : z ∈ R N := root_mem (show z^N = 1 by
    unfold N
    rw [pow_mul,prim.pow_eq_one,one_pow])
  have h := A.conditional_moment (Subalgebra.sum_mem _ fun i _ => root_mem (order i))
    hz prim.pow_eq_one hm hb hB bound few d large
  let s := piAntidiag (univ : Finset ι) d
  let c := Nat.multinomial (univ : Finset ι)
  have eq : (∑ i, u i) ^ d = ∑ a ∈ s, (c a : ℂ) * power u a :=
    sum_pow_eq_sum_piAntidiag univ u d
  have mass : ∑ i ∈ s, c i ≤ r := by
    have e : (Fintype.card ι)^d = ∑ i ∈ s, c i := by
      simpa [c,s] using sum_pow_eq_sum_piAntidiag univ (fun _ : ι => (1:ℕ)) d
    rw [← e]
    exact (Nat.pow_le_pow_left le d).trans (Nat.le_succ _)
  rw [← norm_pow,eq]
  rw [eq] at h
  refine (A.reconstruct s (power u) c (power_root order) hz prim hm (Nat.succ_pos _) mass
    (fun p hp lp => Nat.dvd_factorial hp.pos lp) (by positivity) h).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_bound (ι := ι) d).trans (Nat.pow_le_pow_right (by omega) le)
end CatLib.CyclotomicMean
