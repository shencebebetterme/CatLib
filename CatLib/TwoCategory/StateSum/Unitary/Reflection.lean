/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:06:03 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Pentagon
public import CatLib.TwoCategory.StateSum.Pointed.Stokes

/-! # Orientation reversal for the complex pointed state sum

Closed chains have unit-modulus amplitudes on each legal coloring even
when the original pentagonator is not phase-valued. The proof uses the
categorical gauge to a unitary model and cancellation of boundary terms.
An orientation reversal conjugates the contribution of each coloring.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

namespace StateSum
open Pointed.Pentagon
open scoped ComplexConjugate Classical
variable {V G A : Type*} [Group G] [CommGroup A]

/-- Retain the ordered simplex and reverse only its orientation. -/
def Cell.opposite (c : Cell V) : Cell V := ⟨c.v,!c.pos⟩

/-- Change the orientation of every summand of a chain. -/
def opposite (C : Chain V) := C.map Cell.opposite

@[simp] theorem opposite_twice (C : Chain V) : opposite (opposite C) = C := by
  induction C with
  | nil => rfl
  | cons c C ih => simp [opposite,Cell.opposite] at *; exact ih

theorem boundary_opposite (C : Chain V) (b : Bool) :
    boundary (opposite C) b = boundary C (!b) := by
  unfold boundary opposite
  induction C with
  | nil => rfl
  | cons c C ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]
    have h : faces c.opposite b = faces c (!b) := by
      cases c with
      | mk v p => cases p <;> cases b <;> rfl
    rw [h]

theorem Closed.opposite {C : Chain V} (h : Closed C) : Closed (StateSum.opposite C) := by
  rw [Closed,boundary_opposite,boundary_opposite]
  exact List.Perm.symm h

@[simp] theorem edge_opposite (C : Chain V) (x y : V) :
    Edge (opposite C) x y ↔ Edge C x y := by
  simp [Edge,opposite,Cell.opposite]

@[simp] theorem flat_opposite (C : Chain V) (g : FieldData V G) :
    Flat (opposite C) g ↔ Flat C g := by
  simp [Flat,opposite,Cell.opposite]

theorem legal_opposite (C : Chain V) (g : FieldData V G) :
    Legal (opposite C) g ↔ Legal C g := by
  constructor
  · intro h
    exact ⟨(flat_opposite C g).mp h.flat,fun x y e n => h.outside x y e (by simpa using n)⟩
  · intro h
    exact ⟨(flat_opposite C g).mpr h.flat,fun x y e n => h.outside x y e (by simpa using n)⟩

/-- The set of flat fields including unused slots is independent of orientation. -/
def oppositeColors (C : Chain V) (G : Type*) [Group G] : Color (opposite C) G ≃ Color C G :=
  Equiv.subtypeEquivRight (fun g => legal_opposite C g)

theorem amplitude_opposite (M : Model G A) (C : Chain V) (g : FieldData V G) :
    amplitude M (opposite C) g = (amplitude M C g)⁻¹ := by
  induction C with
  | nil => simp [amplitude,opposite]
  | cons c C ih =>
    change weight M g c.opposite * amplitude M (opposite C) g =
      (weight M g c * amplitude M C g)⁻¹
    rw [ih,mul_inv]
    simp [weight,Cell.opposite]

/-- Extending phase-valued coefficients commutes with the full product. -/
theorem amplitude_complex (N : Model G Circle) (C : Chain V) (g : FieldData V G) :
    amplitude (Unitary.complex N) C g = Circle.toUnits (amplitude N C g) := by
  induction C with
  | nil => exact (map_one _).symm
  | cons c C ih =>
    change weight (Unitary.complex N) g c * amplitude (Unitary.complex N) C g =
      Circle.toUnits (weight N g c * amplitude N C g)
    rw [ih,map_mul]
    congr 1
    unfold weight orient
    split
    · rfl
    · exact (map_inv _ _).symm

variable {C : Chain V} {g : FieldData V G} (M : Model G ℂˣ)

/-- Flatness and closedness kill the boundary comparison of the phase projection. -/
theorem closed_phase [Finite G] (h : Closed C) (l : Flat C g) :
    amplitude M C g = Circle.toUnits (amplitude (Unitary.polar M) C g) := by
  obtain ⟨F⟩ := Unitary.polar_gauge M
  exact (gauge_closed F h l).trans (amplitude_complex _ _ _)

theorem norm_amplitude [Finite G] (h : Closed C) (l : Flat C g) :
    ‖(amplitude M C g).val‖ = 1 := by
  rw [closed_phase M h l]
  exact Circle.norm_coe _

theorem amplitude_conjugate [Finite G] (h : Closed C) (l : Flat C g) :
    (amplitude M (opposite C) g).val = conj (amplitude M C g).val := by
  rw [amplitude_opposite,closed_phase M h l]
  exact Circle.coe_inv_eq_conj _

variable [Fintype V] [Fintype G]

/-- Reversing all orientations conjugates the complex partition function. -/
theorem Z_opposite (h : Closed C) : Z M (opposite C) = conj (Z M C) := by
  unfold Z
  rw [map_mul,map_inv₀,map_pow,map_natCast,map_sum]
  exact congrArg (_ * ·) (Fintype.sum_equiv (oppositeColors C G) _ _
    (fun a => amplitude_conjugate M h ((flat_opposite C a.val).mp a.property.flat)))

/-- The normalized count of legal fields bounds the modulus of the state sum. -/
theorem norm_Z_le (h : Closed C) :
    ‖Z M C‖ ≤ ((Fintype.card G : ℝ) ^ Fintype.card V)⁻¹ * Fintype.card (Color C G) := by
  rw [Z,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  simp [fun a : Color C G => norm_amplitude M h a.property.flat]

/-- For gluing to the reverse with all labels identified, every pair
of simplex contributions cancels before summation. -/
theorem Z_diagonal_double (C : Chain V) :
    Z M (C ++ opposite C) =
      ((Fintype.card G : ℂ) ^ Fintype.card V)⁻¹ * Fintype.card (Color (C ++ opposite C) G) := by
  simp [Z,amplitude_append,amplitude_opposite]

end StateSum
end CatLib.TwoCategory
