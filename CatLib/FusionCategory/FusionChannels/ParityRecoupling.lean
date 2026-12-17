/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:28:25 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Associator
public import CatLib.GroupTheory.ParityCocycle
public import Mathlib.Analysis.Complex.Basic

/-! # Twisting parity-graded recoupling coefficients by semion phases

For any multiplicity-free system graded by `ℤ/2`, the parity three-cocycle
changes the associator on three odd inputs by `-1`. Multiplication of the
exchange on two odd inputs by `i` preserves the forward hexagon. This
construction applies to recoupling coefficients before forming a category.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionChannels.Recoupling

local notation "P" => Multiplicative (ZMod 2)

/-- The sign of the nontrivial parity associator, valued in `ℂ`. -/
def paritySign (a b c : P) : ℂ := Units.val (parityAssociator (-1 : ℂˣ) a b c)

/-- The exchange cochain is `i` on two odd degrees and `1` otherwise. -/
def parityPhase (a b : P) : ℂ := if a.toAdd = 1 ∧ b.toAdd = 1 then Complex.I else 1

theorem paritySign_cocycle (a b c d : P) :
    paritySign a b c * paritySign a (b * c) d * paritySign b c d =
      paritySign (a * b) c d * paritySign a b (c * d) := by
  exact congrArg Units.val ((parityAssociator_isCocycle (-1 : ℂˣ) (by simp) a b c d).symm)

theorem paritySign_sq (a b c : P) : paritySign a b c ^ 2 = 1 := by
  unfold paritySign parityAssociator
  split <;> simp

theorem parityPhase_hexagon (a b c : P) :
    paritySign a b c * parityPhase a (b * c) * paritySign b c a =
      parityPhase a b * paritySign b a c * parityPhase a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp +decide [paritySign, parityAssociator, parityPhase, Complex.I_mul_I]

variable {I : Type} [Fintype I] [DecidableEq I] {N : FusionChannels I}
    (A : N.Recoupling ℂ) (p : I → P)
    (hu : p N.unit = 1) (hp : ∀ a b c, N.allows a b c → p c = p a * p b)

include hp in
theorem graded_pentagon (a b c d e x u z t : I) :
    ∑ y, (paritySign (p a) (p b) (p c) * A.F a b c u x y) *
          (paritySign (p a) (p y) (p d) * A.F a y d e u t) *
          (paritySign (p b) (p c) (p d) * A.F b c d t y z) =
      (paritySign (p x) (p c) (p d) * A.F x c d e u z) *
      (paritySign (p a) (p b) (p z) * A.F a b z e x t) := by
  rw [mul_mul_mul_comm (paritySign (p x) _ _), ← A.pentagon, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : A.F a b c u x y = 0
  · simp [hx]
  by_cases hz : A.F b c d t y z = 0
  · simp [hz]
  have h₁ := A.supported a b c u x y hx
  have h₂ := A.supported b c d t y z hz
  simp only [Bool.and_eq_true] at h₁ h₂
  rw [hp a b x h₁.1.1.1, hp b c y h₁.1.2, hp c d z h₂.1.2, ← paritySign_cocycle]
  ring

/-- Twist `Fᵈₐᵦ꜀` by the parity cocycle. The two signs in each orthogonality
relation cancel and the cocycle identity is exactly the pentagon correction. -/
def parityTwist : N.Recoupling ℂ where
  F a b c d x y := paritySign (p a) (p b) (p c) * A.F a b c d x y
  supported a b c d x y h := A.supported a b c d x y (right_ne_zero_of_mul h)
  rows a b c d x y := by
    rw [← A.rows]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_mul_mul_comm, ← sq, paritySign_sq, one_mul]
  columns a b c d x y := by
    rw [← A.columns]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_mul_mul_comm, ← sq, paritySign_sq, one_mul]
  triangle a b d h := by simp [hu, paritySign, parityAssociator, A.triangle a b d h]
  pentagon := graded_pentagon A p hp

/-- The forward hexagon for the two twisted coefficient arrays follows from
the original hexagon and the scalar semion identity on `ℤ/2`. -/
theorem parityTwist_hexagon (R : I → I → I → ℂ)
    (hexagon : ∀ a b c d i j, ∑ l, A.F a b c d i l * R a l d * A.F b c a d l j =
      R a b i * A.F b a c d i j * R a c j) (a b c d i j : I) :
    let F := (A.parityTwist p hu hp).F
    let T := fun x y z ↦ parityPhase (p x) (p y) * R x y z
    ∑ l, F a b c d i l * T a l d * F b c a d l j = T a b i * F b a c d i j * T a c j := by
  dsimp only [parityTwist]
  rw [mul_mul_mul_comm (parityPhase (p a) (p b)), mul_mul_mul_comm
    (parityPhase (p a) (p b) * _), ← hexagon, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : A.F a b c d i l = 0
  · simp [hl]
  have h := A.supported a b c d i l hl
  simp only [Bool.and_eq_true] at h
  rw [hp b c l h.1.2, ← parityPhase_hexagon]
  ring

end CatLib.FusionChannels.Recoupling
