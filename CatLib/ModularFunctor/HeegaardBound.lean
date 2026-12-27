/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Logarithmic bounds adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.ModularFunctor.SurfaceInvariants
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Heegaard normalization and genus inequalities

Write `s` for the positive three-sphere scalar. With the rank `D = 1/s`,
the genus-`g` scalar is `D^(g-1)` times the vacuum coefficient. These
estimates need only a coefficient of norm at most one and remain valid
under multiplication by a phase.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

/-- The Heegaard normalization of a vacuum coefficient. -/
def heegaardScalar (s : ℝ) (g : ℕ) (v : ℂ) : ℂ := (s : ℂ)⁻¹ ^ ((g : ℤ) - 1) * v

namespace heegaardScalar
variable {s : ℝ} {g : ℕ} {v ω t : ℂ}

theorem stabilize (hs : 0 < s) (g : ℕ) (v : ℂ) :
    heegaardScalar s (g + 1) (s * v) = heegaardScalar s g v := by
  simp only [heegaardScalar, Nat.cast_add, Nat.cast_one]
  exact stabilization_scalar (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')) g v

theorem norm (hs : 0 < s) (g : ℕ) (v : ℂ) :
    ‖heegaardScalar s g v‖ = s ^ (1 - (g : ℤ)) * ‖v‖ := by
  rw [heegaardScalar, norm_mul, norm_zpow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, inv_zpow, ← zpow_neg, neg_sub]

theorem norm_le (hs : 0 < s) (g : ℕ) (hv : ‖v‖ ≤ 1) :
    ‖heegaardScalar s g v‖ ≤ s ^ (1 - (g : ℤ)) := by
  rw [norm hs]
  exact mul_le_of_le_one_right (by positivity) hv

theorem norm_eq_iff (hs : 0 < s) (g : ℕ) (v : ℂ) :
    ‖heegaardScalar s g v‖ = s ^ (1 - (g : ℤ)) ↔ ‖v‖ = 1 := by
  rw [norm hs, mul_eq_left₀ (by positivity : s ^ (1 - (g : ℤ)) ≠ 0)]

/-- A framing anomaly of modulus one does not affect the estimate. -/
theorem norm_le_of_phase (hs : 0 < s) (g : ℕ) (hω : ‖ω‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖ω * heegaardScalar s g v‖ ≤ s ^ (1 - (g : ℤ)) := by
  rw [norm_mul, hω, one_mul]
  exact norm_le hs g hv

/-- A lower bound for any genus supporting a nonzero scalar. -/
theorem log_genus_le (hs : 0 < s) (hs' : s < 1) (ht : t ≠ 0)
    (h : ‖t‖ ≤ s ^ (1 - (g : ℤ))) :
    1 - Real.log ‖t‖ / Real.log s ≤ g := by
  have hle := Real.log_le_log (norm_pos_iff.2 ht) h
  rw [Real.log_zpow] at hle
  have hdiv := (le_div_iff_of_neg (Real.log_neg hs hs')).2 hle
  push_cast at hdiv
  linarith

/-- If a construction gives a splitting of genus at most `n + 1`, the
estimate bounds `n` both logarithmically and by integral thresholds. -/
theorem bounds_of_genus_le (hs : 0 < s) (hs' : s < 1)
    (h : ‖t‖ ≤ s ^ (1 - (g : ℤ))) {n : ℕ} (hg : g ≤ n + 1) :
    ‖t‖ ≤ s ^ (-(n : ℤ)) ∧
    (t ≠ 0 → Real.log ‖t‖ / -Real.log s ≤ n) ∧
    ∀ m : ℕ, s ^ (-(m : ℤ)) < ‖t‖ → m + 1 ≤ n := by
  have hb := h.trans ((zpow_le_zpow_iff_right_of_lt_one₀ hs hs').2
    (show -(n : ℤ) ≤ 1 - (g : ℤ) by omega))
  refine ⟨hb, fun ht => ?_, fun m hm => ?_⟩
  · have hle := log_genus_le hs hs' ht h
    rw [div_neg]
    have hn : (g : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hg
    linarith
  · by_contra hn
    exact hm.not_ge (hb.trans ((zpow_le_zpow_iff_right_of_lt_one₀ hs hs').2 (by omega)))

end heegaardScalar
end CatLib.ModularFunctor
