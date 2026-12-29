/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:57:32 +08:00
-/
module

public import CatLib.Classification.RankFive.LPR12.Elimination
import Mathlib.Tactic.LinearCombination

/-!
# Four Laurent coordinates for the rank-five modification

The sparse pentagons express every entry except 444444 in four units
`A,B,C,D`. Five further pentagons determine those units and force the
exceptional entry to vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.LPR12
open FSymbol.Five
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

abbrev A (P : Data) := P.val 121233
abbrev B (P : Data) := P.val 222314
abbrev C (P : Data) := P.val 222344
abbrev D (P : Data) := P.val 223344

variable (P : Data)

theorem A_ne : A P ≠ 0 := P.single (by decide +kernel)
theorem B_ne : B P ≠ 0 := nz_222314 P
theorem C_ne : C P ≠ 0 := nz_222344 P
theorem D_ne : D P ≠ 0 := P.single (by decide +kernel)

def monomial (w : Powers) := A P ^ w.1 * B P ^ w.2.1 * C P ^ w.2.2.1 * D P ^ w.2.2.2

theorem monomial_ne (w : Powers) : monomial P w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (A_ne P)) (zpow_ne_zero _ (B_ne P)))
    (zpow_ne_zero _ (C_ne P))) (zpow_ne_zero _ (D_ne P))

theorem monomial_add (v w : Powers) :
    monomial P (v+w) = monomial P v * monomial P w := by
  simp only [monomial,Prod.fst_add,Prod.snd_add,zpow_add₀ (A_ne P),zpow_add₀ (B_ne P),
    zpow_add₀ (C_ne P),zpow_add₀ (D_ne P)]
  ac_rfl

namespace Fixed
variable {P} (h : Fixed P)
include h

private theorem initial : ∀ i ∈ seeds, P.val i = monomial P (powers i) := by
  have zer : ∀ p ∈ pivots, powers p.1 = (0,0,0,0) := by decide +kernel
  simp only [seeds,List.mem_append,List.mem_map]
  rintro i (hi|⟨p,hp,rfl⟩)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · change P.val 1 = monomial P (0,0,0,0)
      simp [monomial]
    · change A P = monomial P (1,0,0,0)
      simp [monomial]
    · change B P = monomial P (0,1,0,0)
      simp [monomial]
    · change C P = monomial P (0,0,1,0)
      simp [monomial]
    · change D P = monomial P (0,0,0,1)
      simp [monomial]
  · rw [h p hp,zer p hp]
    simp [monomial]

theorem coordinates (i : ℕ) (hi : covered.contains i = true) :
    P.val i = monomial P (powers i) :=
  P.propagate (monomial_ne P) (monomial_add P) seeds steps steps_valid
    h.initial i (List.contains_iff_mem.mp hi)

theorem entry (i : ℕ) (v : Powers) (w : covered.contains i = true ∧ powers i = v) :
    P.val i = monomial P v :=
  (h.coordinates i w.1).trans (congrArg (monomial P) w.2)

/-- The residual phase is a square root of minus one. -/
theorem phase_sq : D P ^ 2 = -1 := by
  have e : P.val 0 * P.val 0 = P.val 234402 * P.val 222244 * P.val 342423 +
      (P.val 234403 * P.val 232244 * P.val 342433 + 0) := P.sparse 234220434
  rw [h.entry 234402 (-1,0,0,0) (by decide +kernel),
    h.entry 222244 (0,0,0,0) (by decide +kernel),
    h.entry 342423 (0,-1,1,2) (by decide +kernel),
    h.entry 234403 (0,0,0,0) (by decide +kernel),
    h.entry 232244 (0,0,1,0) (by decide +kernel),
    h.entry 342433 (-1,-1,0,0) (by decide +kernel)] at e
  simp [monomial] at e
  field_simp [A_ne P,B_ne P,C_ne P] at e
  apply mul_left_cancel₀ (C_ne P)
  linear_combination -e

theorem exceptional : P.val 444444 = 0 := by
  have e : P.val 444444 * P.val 144444 = P.val 144444 * P.val 144444 * P.val 444444 + 0 :=
    P.sparse 144444444
  rw [h.entry 144444 (0,0,0,2) (by decide +kernel)] at e
  simp [monomial,h.phase_sq] at e
  linear_combination -(1/2)*e

private theorem ratio : A P * C P * D P = -1 := by
  have e : P.val 0 * P.val 0 = P.val 222311 * P.val 212033 * B P +
      (B P * P.val 242033 * C P + 0) := P.sparse 222201343
  rw [h.entry 222311 (0,0,0,0) (by decide +kernel),
    h.entry 212033 (-1,0,0,0) (by decide +kernel),
    h.entry 242033 (0,0,0,1) (by decide +kernel)] at e
  simp [monomial] at e
  field_simp [A_ne P,B_ne P] at e
  apply mul_left_cancel₀ (B_ne P)
  linear_combination -e

private theorem scalar : A P ^ 2 * B P = A P - 1 := by
  have e : P.val 123130 * P.val 1 = P.val 222311 * P.val 213132 * P.val 223210 +
      (B P * P.val 243132 * P.val 223240 + 0) := P.sparse 222311302
  rw [h.entry 123130 (0,0,0,0) (by decide +kernel),
    h.entry 222311 (0,0,0,0) (by decide +kernel),
    h.entry 213132 (0,0,0,0) (by decide +kernel),
    h.entry 223210 (-1,0,0,0) (by decide +kernel),
    h.entry 243132 (1,0,0,0) (by decide +kernel),
    h.entry 223240 (0,0,0,0) (by decide +kernel)] at e
  simp [monomial] at e
  field_simp [A_ne P] at e
  linear_combination -e

private theorem double : A P ^ 2 * B P = 2 := by
  have e : P.val 1 * P.val 323304 = P.val 323300 * P.val 1 * P.val 234403 +
      (P.val 323304 * P.val 344334 * P.val 234443 + 0) := P.sparse 323430334
  rw [h.entry 323304 (1,1,0,0) (by decide +kernel),
    h.entry 323300 (-1,0,0,0) (by decide +kernel),
    h.entry 234403 (0,0,0,0) (by decide +kernel),
    h.entry 344334 (-1,-1,1,1) (by decide +kernel),
    h.entry 234443 (0,0,0,2) (by decide +kernel)] at e
  simp [monomial,h.phase_sq] at e
  field_simp [A_ne P,B_ne P] at e
  linear_combination e - h.ratio

theorem A_eq : A P = 3 := by linear_combination h.double - h.scalar

theorem B_eq : B P = 2/9 := by
  have e := h.double
  rw [h.A_eq] at e
  linear_combination (1/9)*e

theorem C_eq : C P = D P / 3 := by
  have e := h.ratio
  rw [h.A_eq] at e
  linear_combination C P * h.phase_sq - D P / 3 * e

end Fixed
end CatLib.RankFive.LPR12
