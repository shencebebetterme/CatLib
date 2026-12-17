/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:02:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitAbsolute
public import CatLib.FusionCategory.Frobenius.UltrametricBasis
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.Finite

/-! # Spherical completeness of the real-valued limit field

At index i take the last center up to the cutoff whose finitely many
ball tests hold with the prescribed slack. Along the ultrafilter this
index tends to infinity and the slack tends to zero. This works even
when the limiting radii stay away from zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit
open Filter ValuedDescent IsLocalRing
open scoped Classical NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {ι K : Type*} {U : Ultrafilter ι} {ρ : ι → ℕ} (hρ : Tendsto ρ U atTop)
include hρ

theorem diagonal (P : ι → ℕ → Prop) (hp : ∀ n, ∀ᶠ i in U, P i n) :
    ∃ m : ι → ℕ, Tendsto m U atTop ∧ ∀ᶠ i in U, P i (m i) := by
  let m (i : ι) := Nat.findGreatest (P i) (ρ i)
  refine ⟨m, tendsto_atTop.2 fun n => ?_, (hp 0).mono fun i hi =>
    Nat.findGreatest_spec (Nat.zero_le (ρ i)) hi⟩
  exact ((hρ.eventually (eventually_ge_atTop n)).and (hp n)).mono fun i hi =>
    Nat.le_findGreatest hi.1 hi.2

variable [Field K] {w : AbsoluteValue K ℝ≥0} (hw : IsNonarchimedean w)
include hw

theorem spherical : HasSphericalCompleteness (absolute U hw) := by
  apply HasSphericalCompleteness.of_sequences _ (nonarchimedean U hw)
  intro c r _ hr
  choose a ha using fun n => residue_surjective (c n)
  choose f hf using fun n => surj U (a n).val
  obtain ⟨ε, _, hε, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  have approx (n k : ℕ) (hk : k ≤ n) :
      ∀ᶠ i in U, w (f n i - f k i) ≤ r k + ε n := by
    have he : quotient U (f k - f n) = (a k - a n).val := by rw [map_sub, hf, hf]; rfl
    have h := tendsto_residue U hw _ he
    rw [map_sub, ha, ha] at h
    have hlt := (hr k n hk).trans_lt (lt_add_of_pos_right _ (hε n))
    refine (h.eventually_lt_const hlt).mono fun i hi => ?_
    rw [← neg_sub, abs_neg]
    exact hi.le
  let P (i : ι) (n : ℕ) := ∀ k ∈ Finset.range (n+1), w (f n i - f k i) ≤ r k + ε n
  have hp (n) : ∀ᶠ i in U, P i n := (eventually_all_finset _).mpr fun k hk =>
    approx n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  obtain ⟨m, hm, he⟩ := diagonal hρ P hp
  let y (i : ι) := f (m i) i
  have hy (k : ℕ) : ∀ᶠ i in U, w (y i - f k i) ≤ r k + ε (m i) :=
    (he.and (hm.eventually (eventually_ge_atTop k))).mono fun i hi =>
      hi.1 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2))
  have lim (k : ℕ) : Tendsto (fun i => r k + ε (m i)) U (𝓝 (r k)) := by
    simpa using (tendsto_const_nhds (x := r k)).add (ht.comp hm)
  have hy0 : quotient U y ∈ boundedRing U w := by
    have h0 := (bounded_iff U w (f 0)).mp ((hf 0).symm ▸ (a 0).property)
    obtain ⟨C, hc⟩ := h0
    apply (bounded_iff U w y).mpr
    refine ⟨r 0 + 1 + C, ?_⟩
    filter_upwards [hy 0, hc, (lim 0).eventually_lt_const (lt_add_one _)] with i hi hi' hi''
    exact (sub_add_cancel (y i) (f 0 i)) ▸
      (w.add_le (y i - f 0 i) (f 0 i)).trans (add_le_add (hi.trans hi''.le) hi')
  let b : B U w := ⟨quotient U y, hy0⟩
  refine ⟨residue _ b, fun k => ?_⟩
  have hbk : quotient U (y - f k) = (b - a k).val := by rw [map_sub, hf]; rfl
  rw [← ha k, ← map_sub]
  exact le_of_tendsto_of_tendsto (tendsto_residue U hw _ hbk) (lim k) (hy k)

end CatLib.Frobenius.UltraLimit
