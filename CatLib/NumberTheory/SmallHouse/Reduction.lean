/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:15:23 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Finiteness
public import CatLib.NumberTheory.SmallHouse.QuarterTurn
public import CatLib.NumberTheory.SmallHouse.ThirdTurn
public import CatLib.NumberTheory.SmallHouse.DegreeThree

/-! # A squarefree odd conductor for the remaining small dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {x : ℂ} {d : ℝ}

/-- Remove the primary layers over 4 and 3. -/
theorem Small.reduction (s : Small x) (h : IsCyclotomicInteger x) :
    x^2 = 5 ∨ (x^2)^2 - 6*x^2 + 4 = 0 ∨ x ∈ R 60060 := by
  by_cases h5 : x^2 = 5
  · exact .inl h5
  have top : x ∈ R (90090*4) := s.common h h5
  rcases s.remove_eight h5 (by decide) (by decide) top with e|q
  · exact .inr (.inr (s.remove_nine h5 (by decide : 0 < 60060) (by decide) e))
  exact .inr (.inl q)

theorem of_quartic (lo : 2 < d) (h : ((d:ℂ)^2)^2 - 6*(d:ℂ)^2 + 4 = 0) :
    d = Real.sqrt (3 + Real.sqrt 5) := by
  have r : (d^2)^2 - 6*d^2 + 4 = 0 := by exact_mod_cast h
  have e : Real.sqrt 5 = d^2-3 := by
    rw [show (5:ℝ) = (d^2-3)^2 by linarith,Real.sqrt_sq (by nlinarith)]
  rw [e,show 3+(d^2-3) = d^2 by ring,Real.sqrt_sq (by linarith)]

theorem reduction (h : IsCyclotomicInteger (d:ℂ))
    (maximal : ∀ σ : Aut, ‖σ (d:ℂ)‖ ≤ d) (lo : 2 < d) (hi : d ≤ 76/33) :
    Exceptional d ∨ (d : ℂ) ∈ R 60060 := by
  have s : Small (d:ℂ) := ⟨Complex.conj_ofReal _,by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact lo,fun σ => (maximal σ).trans hi⟩
  rcases s.reduction h with e|e|e
  · have v : d^2 = 5 := by exact_mod_cast e
    exact .inl (.inl (.inr (.inl (by rw [← v,Real.sqrt_sq (by linarith)]))))
  · exact .inl (.inl (.inr (.inr (.inl (of_quartic lo e)))))
  · exact .inr e

end CatLib.CyclotomicMean
