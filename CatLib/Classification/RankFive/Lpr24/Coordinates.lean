/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:06:22 +08:00
-/
module

public import CatLib.Classification.RankFive.Lpr24.Elimination

/-!
# Nine Laurent coordinates on normalized LPR24 symbols

Evaluate the exponents of the elimination schedule in the nine
nonzero complex parameters. Every covered entry is the resulting
monomial, so agreement on the parameters forces agreement there.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Lpr24
open FSymbol.Five
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096

abbrev A (P : Data) := P.val 122222
abbrev B (P : Data) := P.val 232333
abbrev C (P : Data) := P.val 233232
abbrev D (P : Data) := P.val 333332
abbrev E (P : Data) := P.val 333333
abbrev F (P : Data) := P.val 333334
abbrev G (P : Data) := P.val 333343
abbrev H (P : Data) := P.val 333421
abbrev K (P : Data) := P.val 334323

variable (P : Data)

theorem A_ne : A P ≠ 0 := nonzero P 122222 (by decide +kernel)
theorem B_ne : B P ≠ 0 := nonzero P 232333 (by decide +kernel)
theorem C_ne : C P ≠ 0 := nonzero P 233232 (by decide +kernel)
theorem D_ne : D P ≠ 0 := nonzero P 333332 (by decide +kernel)
theorem E_ne : E P ≠ 0 := nonzero P 333333 (by decide +kernel)
theorem F_ne : F P ≠ 0 := nonzero P 333334 (by decide +kernel)
theorem G_ne : G P ≠ 0 := nonzero P 333343 (by decide +kernel)
theorem H_ne : H P ≠ 0 := nonzero P 333421 (by decide +kernel)
theorem K_ne : K P ≠ 0 := nonzero P 334323 (by decide +kernel)

def monomial (w : Powers) : ℂ :=
  A P ^ w.1 *
  B P ^ w.2.1 *
  C P ^ w.2.2.1 *
  D P ^ w.2.2.2.1 *
  E P ^ w.2.2.2.2.1 *
  F P ^ w.2.2.2.2.2.1 *
  G P ^ w.2.2.2.2.2.2.1 *
  H P ^ w.2.2.2.2.2.2.2.1 *
  K P ^ w.2.2.2.2.2.2.2.2

theorem monomial_ne (w : Powers) : monomial P w ≠ 0 := by
  unfold monomial
  repeat' apply mul_ne_zero
  all_goals apply zpow_ne_zero
  all_goals first | exact A_ne P | exact B_ne P | exact C_ne P | exact D_ne P | exact E_ne P
                  | exact F_ne P | exact G_ne P | exact H_ne P | exact K_ne P

theorem monomial_add (v w : Powers) :
    monomial P (v+w) = monomial P v * monomial P w := by
  simp only [monomial,Prod.fst_add,Prod.snd_add,zpow_add₀ (A_ne P),zpow_add₀ (B_ne P),
    zpow_add₀ (C_ne P),zpow_add₀ (D_ne P),zpow_add₀ (E_ne P),zpow_add₀ (F_ne P),
    zpow_add₀ (G_ne P),zpow_add₀ (H_ne P),zpow_add₀ (K_ne P)]
  ac_rfl

namespace Fixed
variable {P} (h : Fixed P)
include h

private theorem initial : ∀ i ∈ seeds, P.val i = monomial P (powers i) := by
  have zer : ∀ p ∈ pivots, powers p.1 = (0,0,0,0,0,0,0,0,0) := by decide +kernel
  simp only [seeds,List.mem_append,List.mem_map]
  rintro i (hi|⟨p,hp,rfl⟩)
  · simp only [parameters,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change P.val 1 = monomial P (0,0,0,0,0,0,0,0,0)
      simp [monomial]
    · change A P = monomial P (1,0,0,0,0,0,0,0,0)
      simp [monomial]
    · change B P = monomial P (0,1,0,0,0,0,0,0,0)
      simp [monomial]
    · change C P = monomial P (0,0,1,0,0,0,0,0,0)
      simp [monomial]
    · change D P = monomial P (0,0,0,1,0,0,0,0,0)
      simp [monomial]
    · change E P = monomial P (0,0,0,0,1,0,0,0,0)
      simp [monomial]
    · change F P = monomial P (0,0,0,0,0,1,0,0,0)
      simp [monomial]
    · change G P = monomial P (0,0,0,0,0,0,1,0,0)
      simp [monomial]
    · change H P = monomial P (0,0,0,0,0,0,0,1,0)
      simp [monomial]
    · change K P = monomial P (0,0,0,0,0,0,0,0,1)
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

theorem covered_ne : ∀ i ∈ covered, P.val i ≠ 0 := by
  intro i hi
  rw [h.coordinates i (List.contains_iff_mem.mpr hi)]
  exact monomial_ne P _

end Fixed
end CatLib.RankFive.Lpr24
