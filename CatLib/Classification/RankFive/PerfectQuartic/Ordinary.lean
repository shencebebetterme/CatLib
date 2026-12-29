/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:09:42 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Conductors

/-! # Ordinary contrasts of the four reciprocal codegrees

Each involution supplies a character of order two. If the group is
cyclic, the adjacent contrasts are controlled together by a single
faithful character.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.PerfectQuartic

open QuarticFourier QuarticTrace

variable {G : Type*} [Group G] {N : ℕ} [NeZero N]
    (π : (ZMod N)ˣ →* G) (onto : Function.Surjective π) (even : π (-1) = 1)
    (w : Fin 4 ≃ G) (base : w 0 = 1) (q : Fin 4 → ℝ)
    (estimate : ∀ η : G →* ℂˣ, ‖∑ i, (η (w i):ℂ)*(q i:ℂ)‖^2 ≤
      1 / (DirichletCharacter.conductor (MulChar.ofUnitHom (η.comp π)) : ℝ))
include onto even base estimate

private theorem involution {i : Fin 4} (ne : i ≠ 0) (two : w i ^ 2 = 1) :
    5 * coeff q i ^ 2 ≤ 1 := by
  obtain ⟨η, mode⟩ := pair_mode w base ne two
  have b := estimate η
  rw [mode.norm_sq ne] at b
  have lo := mode.five π onto even
  have h := b.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5)
    (by exact_mod_cast lo))
  linarith

theorem ordinary_bounds [Fintype G] {cyclic : Bool}
    (law : ∀ i j, w (quarticMul cyclic i j) = w i * w j) :
    (∀ i, i ≠ 0 → 5 * coeff q i ^ 2 ≤ 1) ∧
    (cyclic = true → 15 * (coeff q 1 ^ 2 + coeff q 3 ^ 2) ≤ 2) := by
  have sq (i : Fin 4) : w i ^ 2 = w (quarticMul cyclic i i) := by rw [sq, law]
  have two : w 2 ^ 2 = 1 := by
    rw [sq, show quarticMul cyclic 2 2 = 0 by cases cyclic <;> rfl, base]
  cases cyclic
  · refine ⟨fun i ne => involution π onto even w base q estimate ne ?_, by simp⟩
    rw [sq, show quarticMul false i i = 0 by fin_cases i <;> rfl, base]
  have cyc (i : Fin 4) : w i = w 1 ^ i.val := by
    fin_cases i
    · exact base.trans (pow_zero _).symm
    · exact (pow_one _).symm
    · exact (sq 1).symm
    · exact (law 2 1).trans (by rw [← show w 1 ^ 2 = w 2 from sq 1]; exact (pow_succ _ 2).symm)
  obtain ⟨η, move, mode⟩ := faithful_mode w cyc
  have b := estimate η
  rw [mode] at b
  have lo := fifteen π onto even w move
  have h := b.trans (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 15)
    (by exact_mod_cast lo))
  have joint : 15 * (coeff q 1 ^ 2 + coeff q 3 ^ 2) ≤ 2 := by
    rw [coeff, coeff, Fin.sum_univ_four]
    linarith only [h]
  refine ⟨?_, fun _ => joint⟩
  intro i ne
  fin_cases i
  · exact (ne rfl).elim
  · change 5*coeff q 1 ^ 2 ≤ 1
    linarith only [joint, sq_nonneg (coeff q 3)]
  · exact involution π onto even w base q estimate ne two
  · change 5*coeff q 3 ^ 2 ≤ 1
    linarith only [joint, sq_nonneg (coeff q 1)]

end CatLib.RankFive.PerfectQuartic
