/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:00:01 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.Growth
public import CatLib.NumberTheory.CyclotomicOutliers.Power
public import CatLib.NumberTheory.CyclotomicOutliers.LengthBound

/-! # An effective degree bound with a fixed gap above four -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 850000
variable {N M : ℕ} {x z : ℂ}
set_option backward.isDefEq.respectTransparency false
/-- Computable from the house bound H, the number K of exceptions and
the reciprocal gap q. The factorial allows all small prime orders. -/
def degreeCap (H K q : ℕ) : ℕ :=
  let L := lengthCap H
  let d := testPower L q
  K * (L^d+1).factorial * H^d

theorem degree_bound {H K q : ℕ} (cyclo : IsCyclotomicInteger x)
    (bound : ∀ σ : Aut, ‖σ x‖ ≤ H) (few : (outliers 4 x).card ≤ K)
    (hq : 0 < q) (gap : 4 + 1/(q:ℝ) ≤ ‖x‖) :
    (orbit x).card ≤ degreeCap H K q := by
  by_contra! large
  let L := lengthCap H
  let d := testPower L q
  have lt : (K:ℝ) * (L^d+1).factorial * (H:ℝ)^d < (orbit x).card := by
    exact_mod_cast (show K * (L^d+1).factorial * H^d < (orbit x).card from large)
  exact (testPower_gap L hq).not_ge ((pow_le_pow_left₀ (by positivity) gap d).trans
    (power_estimate (short_of_house cyclo bound) (by norm_num) (by positivity) bound few d lt))
end CatLib.CyclotomicMean
