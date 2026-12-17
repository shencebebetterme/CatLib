/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Grading.GradedFPDimension
public import Mathlib.Data.ZMod.Basic

/-! # The index-two grading of a fusion ring (EGNO 3.5.3) -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace CatLib.BasedRingData
variable {ι A : Type*} [Ring A] [Fintype ι] (B : BasedRingData ι A)

/-- If the basis of a fusion subring accounts for half of the total dimension,
membership in it is the neutral degree of a faithful grading by the cyclic group of order two. -/
theorem grading_of_index_two (S : Finset ι) {u : ι} (hu : B.basis u = 1) (unit_mem : u ∈ S)
    (dual : ∀ i ∈ S, B.dual i ∈ S)
    (closed : ∀ i ∈ S, ∀ j ∈ S, ∀ k, B.coeff i j k ≠ 0 → k ∈ S)
    (half : B.globalFPDim = 2 * ∑ i ∈ S, B.fpDim (B.basis i) ^ 2) :
    ∃ γ : B.toPositiveBasis.Grading (Multiplicative (ZMod 2)), γ.IsFaithful ∧
      ∀ i, γ.degree i = 1 ↔ i ∈ S := by
  let d (i : ι) := B.fpDim (B.basis i)
  let h := B.isTransitive_of_unital ⟨u, hu⟩
  have dp (i : ι) : 0 < d i := B.fpDim_basis_pos ⟨u, hu⟩ h i
  have comp : ∑ i ∈ Sᶜ, d i ^ 2 = ∑ i ∈ S, d i ^ 2 := by
    have total := S.sum_add_sum_compl (fun i => d i ^ 2)
    change (∑ i, d i ^ 2) = 2 * ∑ i ∈ S, d i ^ 2 at half
    linarith
  have left {a b j : ι} (ha : a ∈ S) (hj : j ∈ S) (hc : B.coeff a b j ≠ 0) : b ∈ S := by
    rw [B.coeff_rotate] at hc
    simpa only [B.dual_involutive b] using dual _ (closed _ (dual _ hj) _ ha _ hc)
  have right {a b j : ι} (hb : b ∈ S) (hj : j ∈ S) (hc : B.coeff a b j ≠ 0) : a ∈ S := by
    have eq := B.coeff_cyclic a b (B.dual j)
    rw [B.dual_involutive] at eq
    rw [eq] at hc
    simpa only [B.dual_involutive a] using dual _ (closed _ hb _ (dual _ hj) _ hc)
  have outside {a b j : ι} (ha : a ∉ S) (hb : b ∉ S) (hc : B.coeff a b j ≠ 0) : j ∈ S := by
    let p (i k : ι) := (B.coeff a i k : ℝ) * d i * d k
    have nn (i k : ι) : 0 ≤ p i k :=
      mul_nonneg (mul_nonneg (by exact_mod_cast B.mul_nonneg a i k) (dp i).le) (dp k).le
    let f := B.fpDimRingHom ⟨u, hu⟩ h
    have row (i : ι) : ∑ k, p i k = d a * d i ^ 2 := by
      have eq := f.map_mul (B.basis a) (B.basis i)
      conv at eq => lhs; rw [← B.sum_coeff_smul a i, map_sum]
      have prod : ∑ k, (B.coeff a i k : ℝ) * f (B.basis k) = f (B.basis a) * f (B.basis i) := by
        simpa [map_zsmul, zsmul_eq_mul] using eq
      calc
        _ = (∑ k, (B.coeff a i k : ℝ) * f (B.basis k)) * d i := by
          rw [sum_mul]; apply sum_congr rfl; intro k _
          change _ * d i * d k = _ * d k * d i
          ring
        _ = _ := by rw [prod]; change d a * d i * d i = _; ring
    have col (k : ι) : ∑ i, p i k = d a * d k ^ 2 := by
      change (∑ i, ((B.coeff a i k : ℝ) * d i) * d k) = _
      have reg : ∑ i, (B.coeff a i k : ℝ) * d i = d a * d k :=
        ((B.fpDim_isRegularElement ⟨u, hu⟩).2 (B.basis a) k).1
      rw [← sum_mul, reg]
      change d a * d k * d k = _
      ring
    have full (i : ι) (hi : i ∈ S) : ∑ k ∈ Sᶜ, p i k = d a * d i ^ 2 := by
      have sum0 : ∑ k ∈ S, p i k = 0 := sum_eq_zero fun k hk => by
        have hz : B.coeff a i k = 0 := by by_contra e; exact ha (right hi hk e)
        simp [p, hz]
      have partition := S.sum_add_sum_compl (p i)
      rwa [sum0, zero_add, row] at partition
    have capacity : ∑ i, ∑ k ∈ Sᶜ, p i k = d a * ∑ i ∈ S, d i ^ 2 := by
      rw [sum_comm]
      simp_rw [col]
      rw [← mul_sum, comp]
    have used : ∑ i ∈ S, ∑ k ∈ Sᶜ, p i k = d a * ∑ i ∈ S, d i ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl full
    have split := S.sum_add_sum_compl (fun i => ∑ k ∈ Sᶜ, p i k)
    rw [used, capacity] at split
    have zero : ∑ i ∈ Sᶜ, ∑ k ∈ Sᶜ, p i k = 0 := by linarith
    have zrow := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun k _ => nn i k))).mp zero b (mem_compl.mpr hb)
    by_contra hj
    have entry := (sum_eq_zero_iff_of_nonneg (fun k _ => nn b k)).mp zrow j (mem_compl.mpr hj)
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast hc) (dp b).ne') (dp j).ne') entry
  let one' : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have two : one' * one' = 1 := by decide
  have ne : one' ≠ 1 := by decide
  let γ : B.toPositiveBasis.Grading (Multiplicative (ZMod 2)) := {
    degree i := if i ∈ S then 1 else one'
    mul_degree a b j hc := by
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp [ha, hb, closed a ha b hb j hc]
      · have hj : j ∉ S := fun hj => hb (left ha hj hc)
        simp [ha, hb, hj]
      · have hj : j ∉ S := fun hj => ha (right hb hj hc)
        simp [ha, hb, hj]
      · simp [ha, hb, outside ha hb hc, two] }
  have nonempty : Sᶜ.Nonempty := by
    by_contra! empty
    rw [empty] at comp
    simp only [sum_empty] at comp
    exact (sum_pos (fun i _ => sq_pos_of_pos (dp i)) ⟨u, unit_mem⟩).ne' comp.symm
  obtain ⟨i, hi⟩ := nonempty
  refine ⟨γ, fun g => ?_, fun k => by simp [γ, ne]⟩
  have cases : ∀ t : Multiplicative (ZMod 2), t = 1 ∨ t = one' := by decide
  rcases cases g with rfl | rfl
  · exact ⟨u, by simp [γ, unit_mem]⟩
  · exact ⟨i, by simp [γ, mem_compl.mp hi]⟩

end CatLib.BasedRingData
