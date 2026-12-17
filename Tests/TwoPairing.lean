/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:01:08 +08:00
-/
import CatLib.TwoCategory.Pairing.Fourier
import CatLib.TwoCategory.Pairing.Coherence

/-! Direct clients of the pointed two-sort pairing. -/
noncomputable section
namespace TwoPairingTests
open CategoryTheory CatLib.TwoCategory.Pairing

variable {A P : Type*} [AddCommGroup A] [AddCommGroup P]

def dual (A : Type*) [AddCommGroup A] : Table A (AddChar A ℂ) :=
  AddChar.doubleDualEmb

theorem linked (a : A) (ψ : AddChar A ℂ) : framedS (dual A) a ψ = ψ a :=
  framedS_eq _ _ _

example : Nondegenerate (dual (ZMod 3)) := evaluation_nondegenerate _

/-- The two crossing squares used by the trace are the naturality
isomorphisms of the normalized Gray braiding. -/
theorem crossing_product (χ : Table A P) (x : Surface A P) (p : P) :
    let q := loop (gray A P).unit p
    framedS χ x.label p =
      ((braiding χ).naturality (𝟙 x) q).hom.coeff *
      ((braiding χ).naturality q (𝟙 x)).hom.coeff := by
  change framedS χ x.label p = χ x.label p * χ 0 0
  simp

theorem trivial (x : Surface A P) (p : P) :
    winding (0 : Table A P) x p = 𝟙 (loop x p) :=
  (winding_eq_id_iff _ _ _).mpr rfl

/-- A spare label produces exactly the expected transparent sector. -/
def extra (A R : Type*) [AddCommGroup A] [AddCommGroup R] :
    Table (A × R) (AddChar A ℂ) := (dual A).comp (AddMonoidHom.fst A R)

theorem radical {R : Type*} [AddCommGroup R] [Finite A]
    (x : Surface (A × R) (AddChar A ℂ)) :
    (∀ p, winding (extra A R) x p = 𝟙 (loop x p)) ↔ x.label.1 = 0 := by
  rw [surface_transparent_iff]
  change (dual A) x.label.1 = 0 ↔ _
  rw [← map_zero (dual A)]
  exact (evaluation_nondegenerate A).1.eq_iff

#print axioms gray
#print axioms equivalence
#print axioms hexagons
#print axioms braiding
#print axioms normalized
#print axioms framedS_eq
#print axioms surface_transparent_iff
#print axioms particle_transparent_iff
#print axioms centralizes_iff
#print axioms tripleCentralizer
#print axioms doubleCentralizer
#print axioms nondegenerate_iff
#print axioms characterEquiv
#print axioms evaluation_nondegenerate
#print axioms reduced_unique
#print axioms reduced_nondegenerate
#print axioms reducedEquiv
#print axioms framedS_factor
#print axioms row_orthogonality
#print axioms column_orthogonality
#print axioms inversion
#print axioms linked
#print axioms crossing_product
#print axioms trivial
#print axioms radical

end TwoPairingTests
