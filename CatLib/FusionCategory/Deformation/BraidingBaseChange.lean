/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:38:46 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidingAlgebra

/-! # Scalar extension for the joint symbol ideal

The equations for an associator and a braiding commute with any change of
coefficients. For field extensions, the resulting ideal gives the same
points over every common extension and preserves properness.
-/

@[expose] public section
noncomputable section
universe z
open MvPolynomial

namespace CatLib.FusionMultiplicity.Rules

variable {I U R S : Type z} {M : Type} [Fintype I] [DecidableEq I]
    [Fintype M] [DecidableEq M] [CommRing R] [CommRing S] (N : Rules I M)

theorem map_symbolPolynomial (f : R →+* S) (e : N.SymbolEquation) :
    MvPolynomial.map f (N.symbolPolynomial R U e) = N.symbolPolynomial S U e := by
  have h : MvPolynomial.map (σ := N.SymbolCoordinate U) f ∘ X = X := by ext; simp
  rw [symbolPolynomial, map_symbolResidual, h, symbolPolynomial]

/-- The coherence polynomials have integral coefficients. Only the extra
equations require an explicit change of scalars. -/
theorem map_symbolIdeal (f : R →+* S) (P : Set (MvPolynomial (N.SymbolCoordinate U) R)) :
    (N.symbolIdeal P).map (MvPolynomial.map f) = N.symbolIdeal (MvPolynomial.map f '' P) := by
  rw [symbolIdeal, Ideal.map_span, Set.image_union, ← Set.range_comp', symbolIdeal]
  simp only [map_symbolPolynomial]

end CatLib.FusionMultiplicity.Rules
