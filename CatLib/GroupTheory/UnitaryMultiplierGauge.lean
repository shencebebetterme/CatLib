/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:30:48 +08:00
-/
module

public import CatLib.GroupTheory.SymmetricMultiplier
public import CatLib.GroupTheory.RootableUnits
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Unitarizing a complex multiplier on an abelian group

For arbitrary abelian groups, the alternating part of the absolute value
is the complete obstruction to reducing the coefficients to the circle.
No normalization of the original two-cocycle is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.MultiplierGauge

def magnitude : ℂˣ →* ℂˣ :=
  MonoidHom.mk' (fun z => Units.mk0 (‖(z : ℂ)‖ : ℂ)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)))
    (fun z w => Units.ext (by simp))

@[simp] theorem magnitude_apply (z : ℂˣ) : (magnitude z : ℂ) = (‖(z : ℂ)‖ : ℂ) := rfl

def phase : ℂˣ →* ℂˣ := MonoidHom.id ℂˣ / magnitude

@[simp] theorem norm_phase (z : ℂˣ) : ‖(phase z : ℂ)‖ = 1 := by
  change ‖((z / magnitude z : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_div_eq_div_val, magnitude_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr z.ne_zero)]

variable {G : Type*} [CommGroup G] (ψ : G → G → ℂˣ)
  (h : ∀ x y z, ψ x y * ψ (x*y) z = ψ y z * ψ x (y*z))

include h in
theorem phase_cocycle (x y z : G) :
    phase (ψ x y) * phase (ψ (x*y) z) = phase (ψ y z) * phase (ψ x (y*z)) := by
  rw [← map_mul, ← map_mul, h]

include h in
/-- When the norms are symmetric, one can use the actual phase, and
choose the gauge itself to be positive real. -/
theorem exists_positive_gauge (s : ∀ x y, ‖(ψ x y : ℂ)‖ = ‖(ψ y x : ℂ)‖) :
    ∃ c : G → ℂˣ, (∀ x, magnitude (c x) = c x) ∧
      ∀ x y, ψ x y * c (x*y) = c x * c y * phase (ψ x y) := by
  let := rootableByUnitsOfIsAlgClosed ℂ
  obtain ⟨f,hf⟩ := AbelianThreeCocycle.exists_gauge_of_symmetric
    (fun x y => magnitude (ψ x y))
    (fun x y z => by rw [← map_mul, ← map_mul, h])
    (fun x y => Units.ext (congrArg Complex.ofReal (s x y)))
  have id (z : ℂˣ) : magnitude (magnitude z) = magnitude z := by
    apply Units.ext
    rw [magnitude_apply,magnitude_apply,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  refine ⟨fun x => magnitude (f x)⁻¹,fun x => id _,fun x y => ?_⟩
  have eq := congrArg magnitude (hf x y)
  rw [id, map_div, map_mul] at eq
  change ψ x y * magnitude (f (x*y))⁻¹ =
    magnitude (f x)⁻¹ * magnitude (f y)⁻¹ * (ψ x y / magnitude (ψ x y))
  rw [eq, map_inv, map_inv, map_inv]
  rw [← mul_inv, div_div_eq_mul_div, ← mul_div_assoc, mul_comm (ψ x y) (magnitude (f x) * magnitude (f y)),
    inv_mul_cancel_left, div_eq_mul_inv]

include h in
theorem exists_unitary_gauge_iff :
    (∃ (c : G → ℂˣ) (χ : G → G → ℂˣ),
        (∀ x y, ‖(χ x y : ℂ)‖ = 1) ∧
        ∀ x y, ψ x y * c (x*y) = c x * c y * χ x y) ↔
      ∀ x y, ‖(ψ x y : ℂ)‖ = ‖(ψ y x : ℂ)‖ := by
  constructor
  · rintro ⟨c,χ,u,t⟩ x y
    have r (x y) := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (t x y)
    simp only [Units.val_mul,norm_mul,u,mul_one] at r
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (c (x*y)).ne_zero)
    rw [r, mul_comm x y, r, mul_comm]
  · intro s
    obtain ⟨c,_,t⟩ := exists_positive_gauge ψ h s
    exact ⟨c,fun x y => phase (ψ x y),fun _ _ => norm_phase _,t⟩

end CatLib.MultiplierGauge
