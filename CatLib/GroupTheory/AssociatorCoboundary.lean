/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:59:03 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCocycle
public import Mathlib.Algebra.Group.Hom.Defs

/-! # Coboundaries of associator scalars

The coefficients have trivial group action. In the inhomogeneous convention
the differential of a two-cochain is
`δj(a,b,c) = j(b,c) j(a,bc) / (j(ab,c) j(a,b))`.
See EGNO, *Tensor Categories*, §2.6.
-/

@[expose] public section
namespace CatLib
variable {G A : Type*} [Group G] [CommGroup A]

/-- The multiplicative differential `C²(G,A) → C³(G,A)` for trivial coefficients. -/
def associatorCoboundary (j : G → G → A) (a b c : G) : A :=
  (j b c * j a (b*c)) / (j (a*b) c * j a b)

/-- Every coboundary satisfies the five-term associator pentagon. -/
theorem associatorCoboundary_isCocycle (j : G → G → A) : IsAssociatorCocycle (associatorCoboundary j) := by
  intro a b c d
  simp only [associatorCoboundary, mul_assoc, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  simp only [mul_left_comm, mul_comm]

/-- The change of tensorator by `j` compares source `ω` to target `η` when `ω = η · δj`. -/
def IsAssociatorGauge (ω η : G → G → G → A) (j : G → G → A) : Prop :=
  ∀ a b c, ω a b c = η a b c * associatorCoboundary j a b c

/-- Equality of inhomogeneous multiplicative third cohomology classes, expressed by a two-cochain witness. -/
def AssociatorCohomologous (ω η : G → G → G → A) : Prop := ∃ j, IsAssociatorGauge ω η j

/-- A group homomorphism f : H → G pulls the pentagon back to ω(fa,fb,fc). -/
theorem IsAssociatorCocycle.comap {H : Type*} [Group H] {ω : G → G → G → A}
    (hω : IsAssociatorCocycle ω) (f : H →* G) :
    IsAssociatorCocycle (fun a b c => ω (f a) (f b) (f c)) := by
  intro a b c d
  simpa only [map_mul] using hω (f a) (f b) (f c) (f d)

namespace IsAssociatorGauge
variable {ω η : G → G → G → A} {j : G → G → A} (h : IsAssociatorGauge ω η j)
include h

/-- Equality of the scalar products along the tensorator's associativity diagram. -/
theorem coherence (a b c : G) :
    j a b * j (a*b) c * ω a b c = η a b c * j b c * j a (b*c) := by
  have eq := h a b c
  rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq'] at eq
  calc
    _ = ω a b c * (j (a*b) c * j a b) := by ac_rfl
    _ = _ := eq.trans (by ac_rfl)

/-- The unnormalized left unitor forces the unit comparison to be `j(1,1)⁻¹`. -/
theorem left_unit (a : G) :
    (η 1 1 a)⁻¹ = (j 1 1)⁻¹ * j 1 a * (ω 1 1 a)⁻¹ := by
  have eq := h 1 1 a
  simp only [associatorCoboundary, one_mul, mul_div_mul_left_eq_div] at eq
  rw [← div_eq_inv_mul, eq, mul_inv_rev, mul_inv_cancel_left]

/-- The same unit comparison intertwines the right unitors in degree `a`. -/
theorem right_unit (a : G) : η a 1 1 = (j 1 1)⁻¹ * j a 1 * ω a 1 1 := by
  have eq := h a 1 1
  simp only [associatorCoboundary, mul_one, mul_div_mul_right_eq_div] at eq
  rw [← div_eq_inv_mul, eq, mul_left_comm, div_mul_div_cancel]
  simp
end IsAssociatorGauge
end CatLib
