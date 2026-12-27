/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:18:00 +08:00
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.Space
public import Mathlib.Tactic.Module

/-! # The normalized local R-matrix on the weight-two space

With positions numbered from the right and the rescaling of
`CatLib.BraidGroup.LawrenceKrammer.WeightTwo.Space`, a single lowering at the right site
moves left with coefficient one. The remaining columns below are the local braidings of
`WeightTwoFrame` in the same coordinates. -/

@[expose] public section
noncomputable section
namespace CatLib.LawrenceKrammer.WeightTwo

open Finsupp
open scoped Matrix
variable {R : Type*} [CommRing R] (q s : Rˣ)

local notation "β" => ((s⁻¹ : Rˣ) : R)
local notation "δ" => ((s : R) - (s⁻¹ : Rˣ))

/-- Local crossing on mixed words. -/
def crossMixed (i : ℕ) (p : ℕ × ℕ) : Space R :=
  let j := p.1
  let k := p.2
  if i + 1 = j then β ^ 2 • W i k + (1 - β ^ 2) • W j k
  else if i = j then
    if i + 1 = k then (β ^ 2 * (q : R) ^ 2) • W i k + (β * δ) • D k
    else W (i + 1) k
  else if i + 1 = k then β ^ 2 • W j i + (1 - β ^ 2) • W j k
  else if i = k then W j (i + 1)
  else W j k

/-- Local crossing on double lowerings. -/
def crossDouble (i j : ℕ) : Space R :=
  if i = j then D (i + 1)
  else if i + 1 = j then
    β ^ 4 • D i + (β ^ 3 * (q : R) ^ 2 * raiseTwoCoeff q s) • W i j +
      (β ^ 2 * doubleRaiseCoeff q s) • D j
  else D j

/-- The normalized R-matrix on adjacent sites, extended linearly. -/
def crossing (i : ℕ) : Module.End R (Space R) :=
  LinearMap.coprod (linearCombination R (crossMixed q s i))
    (linearCombination R (crossDouble q s i))

theorem crossing_W (i j k : ℕ) : crossing q s i (W j k) = crossMixed q s i (j,k) := by
  simp [crossing, W]

theorem crossing_D (i j : ℕ) : crossing q s i (D j) = crossDouble q s i j := by
  simp [crossing, D]

private theorem crossing_lift_single {i j k : ℕ} (h : j < k) :
    crossing q s i (lift q s (single (j,k) 1)) =
      lift q s (act (β ^ 2) (-(q : R) ^ 2) i (single (j,k) 1)) := by
  have hq : (q : R) * (q⁻¹ : Rˣ) = 1 := q.mul_inv
  have hs : (s : R) * (s⁻¹ : Rˣ) = 1 := s.mul_inv
  rw [lift_single, map_sub, map_smul, map_smul, map_add, map_smul, crossing_W,
    crossing_D, crossing_D]
  rcases lt_trichotomy i j with h₁ | rfl | h₁
  · rcases (Nat.succ_le_of_lt h₁).eq_or_lt with rfl | h₂
    · rw [act_two _ _ rfl h, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [lift_single, crossMixed, crossDouble, ite_eq_left, ite_false,
        show i ≠ i + 1 by omega, show i ≠ k by omega, show i+1 ≠ k by omega,
        raiseTwoCoeff, doubleRaiseCoeff]
      match_scalars <;> grobner
    · rw [act_fix _ _ (Or.inl h₂), lift_single]
      simp [crossMixed, crossDouble, h₁.ne, h₂.ne, (h₁.trans h).ne, (h₂.trans h).ne]
  · rcases (Nat.succ_le_of_lt h).eq_or_lt with rfl | h₂
    · rw [act_six _ _ rfl rfl, map_smul, lift_single]
      simp only [crossMixed, crossDouble, ite_eq_left, ite_false, show i ≠ i+1 by omega,
        show i+1 ≠ i by omega, raiseTwoCoeff, doubleRaiseCoeff]
      match_scalars <;> grobner
    · rw [act_three _ _ rfl h₂, lift_single]
      simp [crossMixed, crossDouble, h.ne, h₂.ne]
  · rcases lt_trichotomy i k with h₂ | rfl | h₂
    · rcases (Nat.succ_le_of_lt h₂).eq_or_lt with rfl | h₃
      · rw [act_four _ _ rfl h₁, map_sub, map_add, map_smul, map_smul, map_smul]
        simp only [lift_single, crossMixed, crossDouble, ite_eq_left, ite_false,
          h₁.ne', show i + 1 ≠ j by omega, show i ≠ i + 1 by omega,
          raiseTwoCoeff, doubleRaiseCoeff]
        match_scalars <;> grobner
      · rw [act_fix _ _ (Or.inr (Or.inr ⟨h₁, h₃⟩)), lift_single]
        simp [crossMixed, crossDouble, h₁.ne', h₂.ne, h₃.ne, show i+1 ≠ j by omega]
    · rw [act_five _ _ rfl h, lift_single]
      simp [crossMixed, crossDouble, h.ne', show i+1 ≠ j by omega]
    · rw [act_fix _ _ (Or.inr (Or.inl h₂)), lift_single]
      simp [crossMixed, crossDouble, h₁.ne', h₂.ne', show i+1 ≠ j by omega, show i+1 ≠ k by omega]

/-- On highest weight vectors the normalized R-matrix is the Lawrence–Krammer matrix
at the parameters (s⁻², −q²). The intertwining identity is integral. -/
theorem crossing_lift {n : ℕ} (i : Fin (n-1)) (x : Pair n → R) :
    crossing q s i (lift q s (emb n x)) =
      lift q s (emb n (genMatrix (β ^ 2) (-(q : R) ^ 2) n i *ᵥ x)) := by
  rw [← act_emb, emb_apply, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_smul, map_smul, map_smul, map_smul, crossing_lift_single q s p.2]

end CatLib.LawrenceKrammer.WeightTwo
end
