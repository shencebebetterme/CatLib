/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:21:15 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Phase

/-! # Rigidity of two conjugate pairs at the smaller primes -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {p n : ℕ} {u v a b : ℂ}

theorem Modes.map (h : Modes p u v) (σ : Aut) : Modes p (σ u) (σ v) :=
  ⟨h.prime,h.large,h.left.map_of_injective σ.injective,h.right.map_of_injective σ.injective,
    σ.injective.ne h.diff,by rw [← map_mul]; exact fun e => h.prod (σ.injective (e.trans (map_one σ).symm))⟩

theorem sign_of_sq (ha : ‖a‖ = 1) (x : (2*a.re)^2 = 4) : a = 1 ∨ a = -1 := by
  have z : a.im = 0 := by nlinarith [sq_coords ha]
  have r : a.re^2 = (1:ℝ)^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp r with e|e
  · left
    exact Complex.ext (by simpa) (by simpa)
  · right
    exact Complex.ext (by simpa) (by simpa)

theorem Modes.real_pairs (h : Modes p u v) (pos : 0 < n) (ma : a ∈ R n) (mb : b ∈ R n)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (bound : ∀ σ : Aut, ∀ k < p, k ≠ 0 →
      |tone (σ u) (σ a) k + tone (σ v) (σ b) k| ≤ 76/33) :
    a = b ∧ (a = 1 ∨ a = -1) := by
  have high (σ : Aut) := (h.map σ).high (torsion_norm ha σ) (torsion_norm hb σ) (bound σ)
  have na : ‖a‖ = 1 := torsion_norm ha (AlgEquiv.refl)
  have nb : ‖b‖ = 1 := torsion_norm hb (AlgEquiv.refl)
  rcases phases_match pos ma mb ha hb high with ⟨x,y⟩|⟨x,y⟩
  · have big : (11:ℝ) ≤ p := by exact_mod_cast h.large
    have cap : |2*a.re + 2*b.re| ≤ 7/2 := by
      have t (r : ℝ) (e : r^2 = 3) : |r| ≤ 7/4 := by nlinarith [sq_abs r]
      linarith [abs_add_le (2*a.re) (2*b.re),t _ x,t _ y]
    have upper := omitted (t := 7/2) (fun k => tone u a k + tone v b k) h.prime.pos
      (bound (AlgEquiv.refl)) (by simpa [tone] using cap) (by norm_num)
    rw [h.second na nb] at upper
    linarith [h.fourth_lb na nb (.inr ⟨rfl,.inr ⟨x,y⟩⟩)]
  have hi : 3417/1000 < |2*a.re + 2*b.re| := high (AlgEquiv.refl)
  refine ⟨?_,sign_of_sq na x⟩
  rcases sign_of_sq na x with rfl|rfl <;> rcases sign_of_sq nb y with rfl|rfl
  all_goals first | rfl | norm_num at hi

end CatLib.CyclotomicMean.Harmonic
