/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:45:03 +08:00
-/
module

public import CatLib.FusionCategory.Witt.SpinCharge
public import CatLib.Models.Ising.Witt
public import CatLib.FusionCategory.ModularHeight.IsingPairFour

/-! # Detecting a prescribed primitive eighth root in a Gauss sum -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open Ising (ζ)

theorem fifth_power :
    ∃ σ : ℂ ≃+* ℂ, σ (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ) ∧
      σ ((ζ^2)⁻¹) = -(ζ ^ 2)⁻¹ ∧ ∀ t : ℂ, t^8 = 1 → σ (σ t) = t := by
  obtain ⟨σ,h⟩ := CyclotomicProjection.power_automorphism (N := 16) (k := 5)
    (by decide) (by decide)
  have hz : σ (ζ ^ 2) = -(ζ ^ 2) := by
    rw [map_pow, h _ Ising.ζ_primitive.pow_eq_one, ← pow_mul,
      show 5*2 = 8+2 from rfl, pow_add,Ising.ζ_pow_eight,neg_one_mul]
  refine ⟨σ.toRingEquiv,?_,?_,?_⟩
  · change σ _ = _
    rw [← Ising.dimension_spin,Ising.spin_root,map_sub,hz,
      show 6 = 2 * 3 from rfl,pow_mul,map_pow,hz]
    ring
  · change σ _ = _
    rw [map_inv₀,hz,inv_neg]
  · intro t ht
    have a : t ^ 16 = 1 := by rw [show 16 = 8*2 from rfl,pow_mul,ht,one_pow]
    change σ (σ _) = _
    rw [h _ a,map_pow,h _ a,← pow_mul,show 5*5 = 8*3+1 from rfl,
      pow_succ,pow_mul,ht,one_pow,one_mul]

theorem charge_neq_unit_plus_root {z t : ℂ} (σ : ℂ ≃+* ℂ)
    (neg : σ z = -z) (nz : z ≠ 0) (fin : IsOfFinOrder t) :
    1 + t ≠ z := by
  intro e
  obtain ⟨m,hm,order⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  have nt := Complex.norm_eq_one_of_pow_eq_one order hm.ne'
  have ns := Complex.norm_eq_one_of_pow_eq_one
    (show (σ t)^m = 1 by rw [← map_pow,order,map_one]) hm.ne'
  have d := congrArg σ e
  rw [map_add,map_one,neg] at d
  have p := parallelogram_law_with_norm ℂ z 1
  rw [show z + 1 = -(σ t) by linear_combination d,show z - 1 = t by linear_combination -e,
    norm_neg,ns,nt,norm_one] at p
  exact nz (norm_eq_zero.mp (by nlinarith [norm_nonneg z]))

private theorem project_nonpositive (t : ℂ) (ht : t ^ 8 = 1) (ne : t ≠ 1) :
    (t + t ^ 3 + t ^ 5 + t ^ 7).re ≤ 0 := by
  have h : (t ^ 4)^2 = 1 := by rw [← pow_mul]; exact ht
  rcases sq_eq_one_iff.mp h with p | p
  · have d : (t ^ 2)^2 = 1 := by rw [← pow_mul]; exact p
    rcases sq_eq_one_iff.mp d with k | k
    · rw [(sq_eq_one_iff.mp k).resolve_left ne]
      norm_num
    · rw [show t+t^3+t^5+t^7 = t * (1 + t^2) * (1 + t^4) by ring,k]
      simp
  · rw [show t+t^3+t^5+t^7 = t * (1 + t^2) * (1 + t^4) by ring,p]
    simp

/-- Averaging the four Galois conjugates detects a coefficient in the
eighth-root basis. A positive coefficient forces an occurrence of the root. -/
theorem eighth_sum_occurs {I : Type*} [Fintype I] (t : I → ℂ) (z : ℂ)
    (hz : z ^ 8 = 1) (ht : ∀ i, t i ^ 8 = 1) (eq : (∑ i, t i) = 2 * z) :
    ∃ i, t i = z := by
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  let x (i : I) := t i / z
  have d (i : I) : x i ^ 8 = 1 := by dsimp [x]; rw [div_pow,ht,hz,div_one]
  have sum : ∑ i, x i = 2 := by
    unfold x
    rw [← Finset.sum_div,eq,mul_div_cancel_right₀ _ nz]
  have f (k : ℕ) (hk : Nat.Coprime 8 k) : (∑ i, x i ^ k) = 2 := by
    obtain ⟨σ,h⟩ := CyclotomicProjection.power_automorphism (N := 8) (k := k)
      (by decide) hk
    have p i := h _ (d i)
    simp_rw [← p,← map_sum,sum,map_ofNat]
  have h : (∑ i, (x i+x i^3+x i^5+x i^7)) = 8 := by
    simp only [Finset.sum_add_distrib,sum,f 3 (by decide),f 5 (by decide),f 7 (by decide)]
    norm_num
  by_contra! bad
  have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ =>
    project_nonpositive (x i) (d i) (mt (div_eq_one_iff_eq nz).mp (bad i)))
  rw [← Complex.re_sum, h] at hh
  norm_num at hh

end CatLib.ModularHeight
