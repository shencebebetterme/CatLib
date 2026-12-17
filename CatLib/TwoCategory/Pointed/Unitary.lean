/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:55:23 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Binary
public import Mathlib.Analysis.Complex.Circle

/-! # Circle-valued pentagonators

Changing coefficients commutes with loop transgression and the reduced
multipliers. In particular the Klein twist has an actual `U(1)` lift,
whose fourth class remains nonzero after extending scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed

variable {G A B : Type*} [Group G] [CommGroup A] [CommGroup B]
    (f : A →* B) (π : G → G → G → G → A)

/-- Change the scalar group of a pentagonator. -/
def mapFour (a b c d : G) : B := f (π a b c d)

variable {π}
theorem mapFour_cocycle (h : IsFourCocycle π) : IsFourCocycle (mapFour f π) := by
  intro a b c d e
  simp only [mapFour, ← map_mul]
  exact congrArg f (h a b c d e)

theorem mapFour_normalized (n : Normalized π) : Normalized (mapFour f π) := by
  constructor <;> intros <;> simp [mapFour, n.one_left, n.one_second, n.one_third, n.one_right]

theorem mapFour_transgress (g : G) (x y z : Stab g) :
    transgress (mapFour f π) g x y z = f (transgress π g x y z) := by
  simp only [transgress_apply, mapFour, map_div, map_mul]

theorem mapFour_torus (g : G) (a : Stab g) (x y : Stab a) :
    torus (mapFour f π) g a x y = f (torus π g a x y) := by
  simp only [torus, doubleTheta, mapFour_transgress, map_div, map_mul]

universe u
theorem detect_four {H K L : Type u} [Group H] [CommGroup K] [CommGroup L]
    {ω : H → H → H → H → K} (r : K →* L) (h : IsFourCocycle ω)
    (e : (mapFour_cocycle r h).cohomologyClass ≠ 0) : h.cohomologyClass ≠ 0 := by
  intro z
  obtain ⟨j, hj⟩ := h.cohomologyClass_eq_zero_iff.mp z
  apply e
  apply (mapFour_cocycle r h).cohomologyClass_eq_zero_iff.mpr
  exact ⟨fun x y z => r (j x y z), by intros; simp [mapFour, hj, fourCoboundary]⟩

namespace Binary

/-- The binary cup product with values in the unit circle. -/
def phase (a b c d : Klein) : Circle :=
  ⟨twist ℂ a b c d, by
    change (twist ℂ a b c d : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    simp only [twist, cup, sign]
    split <;> simp [Units.val_neg]⟩

theorem phase_units : mapFour Circle.toUnits phase = twist ℂ := by
  funext a b c d
  exact Units.ext rfl

private theorem inj : Function.Injective Circle.toUnits :=
  fun _ _ e => Subtype.ext (congrArg Units.val e)

theorem phase_cocycle : IsFourCocycle phase := by
  have h : IsFourCocycle (mapFour Circle.toUnits phase) := phase_units.symm ▸ cocycle ℂ
  intro a b c d e
  apply inj
  simp only [map_mul]
  exact h a b c d e

theorem phase_normalized : Normalized phase := by
  have h : Normalized (mapFour Circle.toUnits phase) := phase_units.symm ▸ normalized ℂ
  unfold mapFour at h
  constructor <;> intros <;> apply inj <;>
    simp only [map_one, h.one_left, h.one_second, h.one_third, h.one_right]

/-- The phase twist is nontrivial in `H⁴(C₂ × C₂,U(1))`. -/
theorem phase_nontrivial : phase_cocycle.cohomologyClass ≠ 0 := by
  apply detect_four Circle.toUnits phase_cocycle
  generalize_proofs h
  revert h
  rw [phase_units]
  exact fun _ => twist_nontrivial ℂ

end Binary
end CatLib.TwoCategory.Pointed
