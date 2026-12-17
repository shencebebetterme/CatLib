/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:02:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitBalls
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Realizing every real size in the limit field

Taking roots of any element of size greater than one gives values
arbitrarily close to one from above. Consecutive powers bracket a
prescribed real size. This supplies exact normalization for the
ultrametric basis construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit
open Filter ValuedDescent IsLocalRing
open scoped Classical NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {ι K : Type*} [Field K] [IsAlgClosed K] {U : Ultrafilter ι}
    {w : AbsoluteValue K ℝ≥0} {u : K} (hu : 1 < w u)
include hu

theorem small_step {a : ℝ≥0} (ha : 1 < a) : ∃ y : K, 1 < w y ∧ w y < a := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w u) ha
  have hn' : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hn
    exact hu.not_ge hn.le
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq u hn'
  rw [← hy, map_pow] at hn hu
  exact ⟨y, lt_of_not_ge fun h => hu.not_ge (pow_le_one₀ zero_le h), lt_of_pow_lt_pow_left₀ _ zero_le hn⟩

theorem near_value {r a : ℝ≥0} (hr : 1 ≤ r) (ha : 1 < a) :
    ∃ y : K, r ≤ w y ∧ w y ≤ r * a := by
  obtain ⟨y, hy, hya⟩ := small_step hu ha
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hr hy
  refine ⟨y ^ (m+1), ?_⟩
  rw [map_pow]
  exact ⟨hm'.le, by rw [pow_succ]; exact mul_le_mul' hm hya.le⟩

variable {ρ : ι → ℕ} (hρ : Tendsto ρ U atTop) (hw : IsNonarchimedean w)
include hρ hw

private theorem realize_ge_one {r : ℝ≥0} (hr : 1 ≤ r) :
    ∃ x, absolute U hw x = r := by
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (1 : ℝ≥0)
  choose y hy using fun n => near_value hu hr (ha n)
  have he : Tendsto (fun i => r * a (ρ i)) U (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).mul (ht.comp hρ)
  let f := y ∘ ρ
  have h : Tendsto (w ∘ f) U (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun i => (hy (ρ i)).1) (fun i => (hy (ρ i)).2)
  have hf : quotient U f ∈ boundedRing U w :=
    (bounded_iff U w f).mpr ⟨r+1, (h.eventually_lt_const (lt_add_one r)).mono fun _ hi => hi.le⟩
  let z : B U w := ⟨_, hf⟩
  exact ⟨residue _ z, tendsto_nhds_unique (tendsto_residue U hw z (f := f) rfl) h⟩

theorem surjective : Function.Surjective (absolute U hw) := by
  intro r
  by_cases h0 : r = 0
  · exact ⟨0, (map_zero _).trans h0.symm⟩
  rcases le_total 1 r with hr | hr
  · exact realize_ge_one hu hρ hw hr
  obtain ⟨x, hx⟩ := realize_ge_one hu hρ hw
    (one_le_inv_iff₀.mpr ⟨lt_of_le_of_ne zero_le (Ne.symm h0), hr⟩)
  exact ⟨x⁻¹, by rw [map_inv₀, hx, inv_inv]⟩

end CatLib.Frobenius.UltraLimit
