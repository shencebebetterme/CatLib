/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:25:02 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Extension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # Conjugacy gives an explicit comparison of restrictions

Insert a conjugating element in each of the four slots, with one homomorphism
on its left and the other on its right. The alternating product witnesses
a monoidal gauge, so an extension can never distinguish conjugate copies
of the same subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

universe u
variable {G H A : Type*} [Group G] [Group H] [CommGroup A]

/-- The prism joining the two three-simplices labelled by `x` and `y`. -/
def prism (π : H → H → H → H → A) (x y : G →* H) (g : H) (a b c : G) : A :=
  π g (y a) (y b) (y c) * π (x a) (x b) g (y c) /
    (π (x a) g (y b) (y c) * π (x a) (x b) (x c) g)

/-- Applying five-object coherence to the five simplices of the prism
makes the inner faces cancel. -/
theorem prism_boundary {π : H → H → H → H → A} (h : IsFourCocycle π) (x y : G →* H)
    (g : H) (e : ∀ a, g * y a = x a * g) (a b c d : G) :
    π (y a) (y b) (y c) (y d) = π (x a) (x b) (x c) (x d) *
      fourCoboundary (prism π x y g) a b c d := by
  have p := congrArg Additive.ofMul (h g (y a) (y b) (y c) (y d))
  have q := congrArg Additive.ofMul (h (x a) g (y b) (y c) (y d))
  have r := congrArg Additive.ofMul (h (x a) (x b) g (y c) (y d))
  have s := congrArg Additive.ofMul (h (x a) (x b) (x c) g (y d))
  have t := congrArg Additive.ofMul (h (x a) (x b) (x c) (x d) g)
  apply Additive.ofMul.injective
  simp only [prism,fourCoboundary,map_mul,e,ofMul_mul,ofMul_div] at p q r s t ⊢
  linear_combination (norm := abel) p - q + r - s + t

/-- Identity-degree monoidal equivalence on conjugate restrictions. -/
def conjugateGauge (N : Model H A) (x y : G →* H) (g : H)
    (e : ∀ a, g * y a = x a * g) :
    Gauge (restrict y N) (restrict x N) (MonoidHom.id G) :=
  Gauge.ofCochain (j := prism N.scalar x y g)
    (by constructor <;> intros <;> simp [prism,N.normalized.one_left,N.normalized.one_second,
      N.normalized.one_third,N.normalized.one_right])
    (prism_boundary N.cocycle x y g e)

section Classes
variable {G H K A : Type u} [Group G] [Group H] [Group K] [CommGroup A]

theorem conjugate_restriction (x y : G →* H) (g : H) (e : ∀ a, g * y a = x a * g)
    (c : Fourth H A) : restriction A y c = restriction A x c := by
  obtain ⟨_,h,n,rfl⟩ := normalized_representative c
  rw [restriction_apply,restriction_apply]
  exact (fixed_iff _ _).mp ⟨conjugateGauge (Model.twist h n) x y g e⟩

/-- Detect failure of extension by two copies in the subgroup which
are conjugate in the proposed ambient group. -/
theorem obstructed_by_conjugacy (i : G →* H) (M : Model G A) (x y : K →* G)
    (g : H) (e : ∀ a, g * i (y a) = i (x a) * g)
    (h : restriction A y M.cocycle.cohomologyClass ≠
      restriction A x M.cocycle.cohomologyClass) : obstruction i M ≠ 0 := by
  intro z
  obtain ⟨c,hc⟩ := (QuotientAddGroup.eq_zero_iff _).mp z
  apply h
  rw [← hc,← restriction_comp,← restriction_comp]
  exact conjugate_restriction _ _ g e c

end Classes
end CatLib.TwoCategory.Structural.Rigidity
