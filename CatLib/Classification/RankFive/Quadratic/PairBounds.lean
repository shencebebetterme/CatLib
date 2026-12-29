/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:49:57 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticConjugatePair
public import CatLib.Classification.RankFive.Quadratic.RationalSieve

/-!
# Reciprocal masses of quadratic codegree pairs in rank five

The elementary inequalities in §12 of S. Palcoux, *Grothendieck
rings of complex fusion categories: rank 5*, combine the conductor
estimate with divisibility of the trace and norm. We keep the same
totally positive pair and unit equations as in rank four.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open QuadraticCharacter

theorem discr_range {m : ℕ} (large : 1 < m) (sf : Squarefree m) :
    fundamentalDiscriminant m ∈ smallDiscriminants ∨ 26 ≤ fundamentalDiscriminant m := by
  have four : ¬ 4 ∣ m := Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two
  have nine : ¬ 9 ∣ m := Nat.squarefree_iff_prime_squarefree.mp sf 3 Nat.prime_three
  have twentyFive : ¬ 25 ∣ m := Nat.squarefree_iff_prime_squarefree.mp sf 5 Nat.prime_five
  simp only [fundamentalDiscriminant,smallDiscriminants,List.mem_cons,List.not_mem_nil]
  split <;> omega

theorem discr_split {c : ℕ} (a : c ∈ smallDiscriminants ∨ 26 ≤ c) :
    c = 5 ∨ c = 8 ∨ 12 ≤ c := by
  simp [smallDiscriminants] at a
  omega

variable {c : ℕ}

theorem mass_sq_le (P : ConjugatePair c) {j : ℕ} (size : 4*c ≤ j*P.trace) :
    (c:ℝ)*P.mass^2 ≤ c*P.gap^2 + j*P.mass := by
  have n : 0 < (P.norm:ℝ) := by exact_mod_cast P.norm_pos
  have h : 4*(c:ℝ) ≤ j*(P.trace:ℝ) := by exact_mod_cast size
  rw [P.mass_sq, mul_add]
  apply add_le_add le_rfl
  rw [← P.mass_norm] at h
  field_simp
  linarith only [h]

theorem ordinary_mass_sq (P : ConjugatePair c) (size : 4*c ≤ P.trace)
    (proj : P.gap^2 ≤ 1/(c:ℝ)) (cp : 0 < c) :
    (c:ℝ)*P.mass^2 ≤ 1+P.mass := by
  have b := mass_sq_le P (j:=1) (by simpa using size)
  have pos : 0 < (c:ℝ) := by exact_mod_cast cp
  norm_num at b
  linarith only [b,(le_div_iff₀ pos).mp proj]

theorem rational_mass_sq (P : ConjugatePair c) {L : ℕ} (pl : 0 < L)
    (norm : L^2 ∣ P.norm) (proj : P.gap^2 ≤ 1/(c:ℝ)) :
    P.mass^2 ≤ 1/(c:ℝ) + 4/(L:ℝ)^2 := by
  rw [P.mass_sq]
  exact add_le_add proj (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast Nat.le_of_dvd P.norm_pos norm))

theorem rational_cases (P : ConjugatePair c) (size : 4*c ≤ P.trace)
    (proj : P.gap^2 ≤ 1/(c:ℝ)) (disc : c ∈ smallDiscriminants ∨ 26 ≤ c)
    {f g h : ℕ} (hf : 3 ≤ f) (fg : f ≤ g) (gh : g ≤ h)
    (no3 : f = 3 → 4 ≤ g ∧ 12 ≤ c) (no4 : g = 4 → f ≠ 4 ∧ h ≠ 4)
    (norm : (Nat.lcm f (Nat.lcm g h))^2 ∣ P.norm)
    (tr : P.mass = 1 - 1/(f:ℝ) - 1/(g:ℝ) - 1/(h:ℝ)) :
    Shortlist f g h c := by
  have hc : 5 ≤ c := by have := discr_split disc; omega
  have l : 0 < Nat.lcm f (Nat.lcm g h) :=
    Nat.lcm_pos (by omega) (Nat.lcm_pos (by omega) (by omega))
  have a : RationalBounds f g h c P.mass :=
    ⟨hf,by omega,by omega,fg,gh,by omega,hc,by omega,tr,
      ordinary_mass_sq P size proj (by omega),rational_mass_sq P l norm proj⟩
  exact a.shortlist (fun h => disc.resolve_right (by omega))

/-- The two norm exceptions with equal terminal codegrees. -/
theorem no_four_eight (P : ConjugatePair c) (disc : c = 5) (proj : P.gap^2 ≤ 1 / c)
    (d : c ∣ P.trace) (norm : 64 ∣ P.norm) (h : P.mass = 1 / 2) : False := by
  subst c
  norm_num at proj
  have z := P.mass_sq
  have t := P.mass_norm
  rw [h] at z t
  have n : 0 < (P.norm:ℝ) := by exact_mod_cast P.norm_pos
  have r : 1/20 ≤ 4/(P.norm:ℝ) := by linarith only [z,proj]
  have b : P.norm ≤ 80 := by
    exact_mod_cast (show (P.norm:ℝ) ≤ 80 by linarith only [(le_div_iff₀ n).mp r])
  have w : P.norm = 2*P.trace := by
    exact_mod_cast (show (P.norm:ℝ) = 2*P.trace by linarith only [t])
  have := P.norm_pos
  omega

theorem no_five_eight (P : ConjugatePair c) (disc : c = 8) (proj : P.gap^2 ≤ 1 / c)
    (d : c ∣ P.trace) (norm : 25 ∣ P.norm) (h : P.mass = 2 / 5) : False := by
  subst c
  norm_num at proj
  have z := P.mass_sq
  have t := P.mass_norm
  rw [h] at z t
  have n : 0 < (P.norm:ℝ) := by exact_mod_cast P.norm_pos
  have r : 7/200 ≤ 4/(P.norm:ℝ) := by linarith only [z,proj]
  have b : P.norm ≤ 115 := by
    exact_mod_cast (show (P.norm:ℝ) ≤ 115 by linarith only [(le_div_iff₀ n).mp r])
  have w : 2*P.norm = 5*P.trace := by
    exact_mod_cast (show 2*(P.norm:ℝ) = 5*P.trace by linarith only [t])
  have := P.norm_pos
  have e := P.discriminant
  rw [show P.norm = 100 by omega,show P.trace = 40 by omega] at e
  by_cases k : P.coeff ≤ 12
  · nlinarith only [e,Nat.pow_le_pow_left k 2]
  · nlinarith only [e,Nat.pow_le_pow_left (show 13 ≤ P.coeff by omega) 2]

end CatLib.RankFive.Quadratic
