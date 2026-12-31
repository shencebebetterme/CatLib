/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:24:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConfigurationPencil

/-! # The regular locus of parallel lines and a global section. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Filter Function Set Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable {n : ℕ}


abbrev Distinct (n : ℕ) := {u : Pair n × Pair n // u.1 ≠ u.2}

def discr (z : Points n) : ℂ :=
  ∏ u : Distinct n, (collision z u.val.1 - collision z u.val.2)

theorem regular (z : Points n) :
    discr z ≠ 0 ↔ Injective (collision z) := by
  simp only [discr, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    sub_ne_zero]
  refine ⟨fun h u v e => by_contra fun he => h ⟨(u,v),he⟩ e,
    fun h u => h.ne u.property⟩

theorem analytic_collision (u : Pair n) (z : Points n) :
    AnalyticAt ℂ (fun w => collision w u) z := by
  have ap (i : Fin n) : AnalyticAt ℂ (fun w : Points n => w i) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt z
  exact ((ap u.val.2).sub (ap u.val.1)).div_const

theorem analytic_discr (z : Points n) : AnalyticAt ℂ discr z :=
  Finset.analyticAt_fun_prod _ fun u _ =>
    (analytic_collision u.val.1 z).sub (analytic_collision u.val.2 z)

theorem discr_dense (z : Points n) : ∃ᶠ q in 𝓝 z, discr q ≠ 0 := by
  have ht : Tendsto (fun c : ℂ => z + c • start n) (𝓝[≠] 0) (𝓝 z) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  apply ht.frequently
  apply Eventually.frequently
  simp only [discr, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    sub_ne_zero, eventually_all]
  intro u
  have adjust (c : ℂ) (v : Pair n) :
      collision (z + c • start n) v = collision z v + c * collision (start n) v := by
    simp only [collision, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have ne := (distinct n).ne u.property
  by_cases e : collision z u.val.1 = collision z u.val.2
  · filter_upwards [self_mem_nhdsWithin] with c hc
    rw [adjust,adjust,e]
    exact fun he => ne (mul_left_cancel₀ (show c ≠ 0 from hc) (add_left_cancel he))
  exact ht.eventually ((((analytic_collision u.val.1 z).continuousAt.sub
    (analytic_collision u.val.2 z).continuousAt).eventually_ne (sub_ne_zero.mpr e)).mono
      fun _ h => sub_ne_zero.mp h)

def far (z : Points n) : ℂ := ((1 + ∑ i, ‖collision z i‖ : ℝ) : ℂ)

theorem continuous_far (n : ℕ) : Continuous (@far n) := by
  have hc (u : Pair n) : Continuous fun z => collision z u :=
    continuous_iff_continuousAt.mpr fun z => (analytic_collision u z).continuousAt
  unfold far
  fun_prop

theorem far_outside (z : Points n) : far z ∉ range (collision z) := by
  rintro ⟨u, e⟩
  have h : ‖collision z u‖ < 1 + ∑ i, ‖collision z i‖ :=
    lt_add_of_pos_of_le zero_lt_one (Finset.single_le_sum (f := fun i => ‖collision z i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ u))
  rw [e, far, Complex.norm_real, Real.norm_eq_abs] at h
  exact (not_lt_of_ge (le_abs_self _)) h

theorem start_outside (n : ℕ) : 0 ∉ range (collision (start n)) := by
  rintro ⟨u, e⟩
  rw [← rational] at e
  have : value u = 0 := by exact_mod_cast e
  exact (ne_of_lt (show value u < 0 by unfold value; exact neg_neg_of_pos (by positivity))) this

theorem continuous_travel (n : ℕ) : Continuous fun p : Points n × ℂ => travel p.1 p.2 := by
  unfold travel
  fun_prop

end CatLib.Frobenius.Pencil
