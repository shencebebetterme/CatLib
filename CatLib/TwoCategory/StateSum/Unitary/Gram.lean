/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:08:47 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Reflection
public import Mathlib.Analysis.Matrix.Order

/-! # A positive kernel of pointed state sums

Consider chains on the same vertex set with the same active edge set.
Pair two chains by identifying every edge variable and reversing the
orientation of the second chain. When each paired chain is closed, the
resulting partition functions form a positive semidefinite matrix.
The rows of a Gram factor are the phase amplitudes extended by zero on
illegal fields. This pairing may identify internal as well as boundary
variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

namespace StateSum
open Pointed.Pentagon
open scoped Classical Matrix ComplexOrder

variable {I V G : Type*} [Group G]

/-- Shared edges make legality for the union equivalent to simultaneous legality.
The two sets of flatness constraints may still differ. -/
theorem legal_pair {C D : Chain V} (e : ∀ x y, Edge C x y ↔ Edge D x y) (g : FieldData V G) :
    Legal (C ++ opposite D) g ↔ Legal C g ∧ Legal D g := by
  have eq (x y : V) : Edge (C ++ opposite D) x y ↔ Edge D x y := by
    rw [edge_append,edge_opposite,e,or_self]
  constructor
  · intro h
    have t := h.flat
    rw [flat_append,flat_opposite] at t
    exact ⟨⟨t.1,fun x y d n => h.outside x y d (by rwa [eq,← e])⟩,
      ⟨t.2,fun x y d n => h.outside x y d (by rwa [eq])⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨by rw [flat_append,flat_opposite]; exact ⟨a.flat,b.flat⟩,
      fun x y d n => b.outside x y d (by rwa [← eq x y])⟩

/-- The amplitude of a phase model with illegal fields set to zero. -/
def states (N : Model G Circle) (C : I → Chain V) : Matrix I (FieldData V G) ℂ :=
  Matrix.of fun i g => if Legal (C i) g then (amplitude N (C i) g : Circle) else 0

variable [Fintype G] [Fintype V]

/-- Pairing kernel with all edge variables identified. -/
def paired (M : Model G ℂˣ) (C : I → Chain V) : Matrix I I ℂ :=
  Matrix.of fun i j => Z M (C i ++ opposite (C j))

/-- For a phase-valued twist the Gram formula needs no closedness assumption. -/
theorem phase_gram (N : Model G Circle) (C : I → Chain V)
    (e : ∀ i j x y, Edge (C i) x y ↔ Edge (C j) x y) :
    paired (Unitary.complex N) C = ((Fintype.card G : ℝ) ^ Fintype.card V)⁻¹ •
      (states N C * (states N C)ᴴ) := by
  ext i j
  rw [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_natCast,Matrix.mul_apply]
  unfold paired
  rw [Matrix.of_apply,Z]
  congr 1
  let p := Legal (C i ++ opposite (C j)) (G := G)
  rw [← Fintype.sum_subtype_add_sum_subtype p
    (fun g => states N C i g * (states N C)ᴴ g j)]
  have hz : (∑ g : {g // ¬ p g}, states N C i g.val * (states N C)ᴴ g.val j) = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    have n : ¬ (Legal (C i) g.val ∧ Legal (C j) g.val) :=
      fun h => g.property ((legal_pair (e i j) g.val).mpr h)
    by_cases l : Legal (C i) g.val
    · simp [states,show ¬ Legal (C j) g.val from fun r => n ⟨l,r⟩]
    · simp [states,l]
  rw [hz,add_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨a,b⟩ := (legal_pair (e i j) g.val).mp g.property
  rw [amplitude_complex,amplitude_append,amplitude_opposite]
  change ((amplitude N (C i) g.val * (amplitude N (C j) g.val)⁻¹ : Circle) : ℂ) = _
  rw [Circle.coe_mul,Circle.coe_inv_eq_conj]
  simp [states,a,b]

/-- The gauge factors on the boundary disappear for each closed pairing.
The same phase Gram factor then works simultaneously for all entries. -/
theorem paired_gram (M : Model G ℂˣ) (C : I → Chain V)
    (e : ∀ i j x y, Edge (C i) x y ↔ Edge (C j) x y)
    (closed : ∀ i j, Closed (C i ++ opposite (C j))) :
    paired M C = ((Fintype.card G : ℝ) ^ Fintype.card V)⁻¹ •
      (states (Unitary.polar M) C * (states (Unitary.polar M) C)ᴴ) := by
  rw [← phase_gram _ C e]
  obtain ⟨F⟩ := Unitary.polar_gauge M
  exact Matrix.ext fun i j => Z_gauge F (closed i j)

/-- Positivity for the common-edge pairing of oriented chains. -/
theorem paired_positive [Finite I] (M : Model G ℂˣ) (C : I → Chain V)
    (e : ∀ i j x y, Edge (C i) x y ↔ Edge (C j) x y)
    (closed : ∀ i j, Closed (C i ++ opposite (C j))) : (paired M C).PosSemidef := by
  rw [paired_gram M C e closed]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity)

end StateSum
end CatLib.TwoCategory
