/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:09:20 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.Orbit

/-! # Finitely many bounded cyclotomic integers with few large conjugates -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {x : ℂ}

/-- A sample computes the uniform mean on the distinct conjugates, even
when the power lies in a proper subfield. -/
theorem Sample.mass_orbit {N : ℕ} (A : Sample N) (hx : x ∈ R N) (d : ℕ) :
    (orbit x).card * A.mass (x ^ d) = ∑ y ∈ orbit x, (‖y‖ ^ d) ^ 2 := by
  have ix := integral A.pos hx
  have h (y : ℂ) (hy : y ∈ orbit x) : A.mass (x ^ d) = A.mass (y ^ d) := by
    obtain ⟨σ,rfl⟩ := (mem_orbit ix).mp hy
    rw [← map_pow, A.mass_perm σ (Subalgebra.pow_mem _ hx d)]
  rw [← nsmul_eq_mul,← sum_const,sum_congr rfl h]
  unfold mass
  simp only [← Finset.sum_div,map_pow,norm_pow]
  rw [sum_comm]
  simp_rw [orbit_sum ix _ (fun z => (‖z‖ ^ d) ^ 2)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr A.nonempty.ne')]

/-- An outlier is a conjugate outside the indicated closed disk. -/
def outliers (b : ℝ) (x : ℂ) := (orbit x).filter fun y => b < ‖y‖

theorem moment_le {b B : ℝ} (hb : 0 < b) {K : ℕ}
    (bound : ∀ σ : Aut, ‖σ x‖ ≤ B) (few : (outliers b x).card ≤ K) (d : ℕ)
    (large : K * (B ^ d) ^ 2 < (orbit x).card * (b ^ d) ^ 2)
    {N : ℕ} (A : Sample N) (hx : x ∈ R N) :
    A.mass (x ^ d) ≤ (2 * b ^ d) ^ 2 := by
  have ix := integral A.pos hx
  have pos : 0 < (orbit x).card := card_pos.mpr ⟨x,(mem_orbit ix).mpr ⟨AlgEquiv.refl,rfl⟩⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr pos)
  rw [A.mass_orbit hx d]
  have e (y : ℂ) (hy : y ∈ orbit x) :
      (‖y‖ ^ d) ^ 2 ≤ (b ^ d) ^ 2 + if b < ‖y‖ then (B ^ d) ^ 2 else 0 := by
    split
    · obtain ⟨σ,rfl⟩ := (mem_orbit ix).mp hy
      exact le_add_of_nonneg_of_le (sq_nonneg _)
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (bound σ) d) 2)
    · rename_i h
      rw [add_zero]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) d) 2
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have k := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr few) (sq_nonneg (B ^ d))
  unfold outliers at k
  rw [mul_pow]
  linarith only [k,large,show 0 ≤ (orbit x).card * (b ^ d) ^ 2 by positivity]

/-- For fixed house bound and fixed K there are only finitely many cyclotomic
integers outside a disk that have at most K conjugates outside that disk.
No bound on the conductor, degree or distance to the disk is needed. -/
theorem finite_outliers {b B : ℝ} (hb : 0 < b) (K : ℕ) :
    {x : ℂ | IsCyclotomicInteger x ∧ (∀ σ : Aut, ‖σ x‖ ≤ B) ∧
      (outliers b x).card ≤ K ∧ b < ‖x‖}.Finite := by
  by_contra bad
  let z := (show Set.Infinite _ from bad).natEmbedding
  obtain ⟨L,H⟩ := bounded_length B
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨l,v,root,sum⟩ := fixed_length U (z := fun n => (z n).val) (L := L)
    (fun n => H _ (z n).property.1 (z n).property.2.1)
  have ne (n i) : v n i ≠ 0 := (root n i).isUnit.ne_zero
  obtain ⟨k,stable,ek⟩ := ((stabilize U v ne).and sum).exists
  apply (z k).property.2.2.2.not_ge
  rw [ek]
  refine upper_of_moments U v root k ne stable hb.le (by norm_num : (0:ℝ) ≤ 2) ?_ AlgEquiv.refl
  intro d
  obtain ⟨r,hr⟩ := exists_nat_gt (K * (B ^ d) ^ 2 / (b ^ d) ^ 2)
  have inj : Function.Injective (fun n => (z n).val) := Subtype.val_injective.comp z.injective
  have ev := ((finite_house_degree r B).preimage inj.injOn).eventually_cofinite_notMem
  filter_upwards [sum, ev.filter_mono ((Ultrafilter.of_le _).trans atTop_le_cofinite)] with n hn h N A hx
  rw [← hn] at hx ⊢
  have high : r < (orbit (z n).val).card := lt_of_not_ge fun e =>
    h ⟨integral A.pos hx,e,(z n).property.2.1⟩
  exact moment_le hb (z n).property.2.1 (z n).property.2.2.1 d
    ((div_lt_iff₀ (by positivity)).mp (hr.trans (Nat.cast_lt.mpr high))) A hx

end CatLib.CyclotomicMean
