/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:33:15 +08:00
-/
module

public import CatLib.NumberTheory.UnitSubspaces
public import CatLib.NumberTheory.SUnitProduct

/-!
# A number-field input for proper unit finiteness

Normalize each complex place with multiplicity two and each finite place
by its residue cardinality. With these normalizations the exponent-one
subspace estimate suffices for every weighted proper unit equation.
-/

@[expose] public section
namespace CatLib.SUnits
open NumberField IsDedekindDomain

variable (K : Type*) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- The exponent-one subspace estimate for unit tuples supported on `S`
with all infinite places included. The bound ranges over independent linear
forms, and the exceptional sets are proper linear subspaces. -/
def SubspaceEstimate (hS : S.Finite) (I : Type*) : Prop :=
  let := hS.fintype
  UnitEquation.SubspaceBound (S.unit K) I (weight K S)

/-- Applying the product formula and the linear covering argument to a
number field gives finiteness of every proper normalized unit equation,
conditional on the indicated case of the subspace theorem. -/
theorem finite_properUnitSolutions {hS : S.Finite} {I : Type*} [Fintype I]
    (bound : SubspaceEstimate K S hS I) :
    (properUnitSolutions (S.unit K) I).Finite := by
  let := hS.fintype
  exact UnitEquation.SubspaceBound.finite_properUnitSolutions
    (w := weight K S) bound (weight_one K S) (prod_weight K S)

end CatLib.SUnits
