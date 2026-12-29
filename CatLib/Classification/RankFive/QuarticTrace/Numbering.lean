/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:58:38 +08:00
-/
module

public import CatLib.NumberTheory.QuarticFourier

/-! # Rational pairings of four real conjugates

The action of a group of order four fixes one pairing. The Klein
action fixes all three. We keep the two actions in the common
numbering from `QuarticFourier.numbered_group`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.QuarticTrace

open QuarticFourier

/-- Invariance of a real expression under all automorphisms over the rationals. -/
def Fixed (x : ℝ) : Prop := ∀ τ : ℂ ≃ₐ[ℚ] ℂ, τ (x : ℂ) = (x : ℂ)

theorem Fixed.sq_div {x y : ℝ} (hx : Fixed x) (hy : Fixed y) : Fixed (x^2/y) := by
  intro τ
  rw [Complex.ofReal_div, Complex.ofReal_pow, map_div₀, map_pow, hx, hy]

/-- Four roots numbered compatibly with the Galois action. -/
def Numbered (cyclic : Bool) (x : Fin 4 → ℝ) : Prop :=
  ∀ τ : ℂ ≃ₐ[ℚ] ℂ, ∃ i : Fin 4, ∀ j : Fin 4, τ (x j : ℂ) = (x (quarticMul cyclic i j) : ℂ)

variable {cyclic : Bool} {x : Fin 4 → ℝ}

theorem Numbered.fixed (h : Numbered cyclic x) :
    Fixed (x 0 * x 1 * x 2 * x 3) ∧ Fixed (x 0 + x 1 + x 2 + x 3) ∧
    Fixed (x 0 * x 2 + x 1 * x 3) ∧ Fixed ((x 0 + x 2) * (x 1 + x 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro τ
    obtain ⟨i, hi⟩ := h τ
    simp only [Complex.ofReal_mul, Complex.ofReal_add, map_mul, map_add, hi]
    cases cyclic <;> fin_cases i <;> norm_num [quarticMul] <;> ring

theorem Numbered.klein (h : Numbered false x) :
    Fixed (x 0 * x 1 + x 2 * x 3) ∧ Fixed (x 0 * x 3 + x 1 * x 2) := by
  constructor
  all_goals
    intro τ
    obtain ⟨i, hi⟩ := h τ
    simp only [Complex.ofReal_mul, Complex.ofReal_add, map_mul, map_add, hi]
    fin_cases i <;> norm_num [quarticMul] <;> ring

end CatLib.RankFive.QuarticTrace
