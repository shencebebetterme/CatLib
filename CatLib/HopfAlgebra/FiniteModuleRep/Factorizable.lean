/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:13:25 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.IntegralCharacter
public import CatLib.HopfAlgebra.FiniteModuleRep.Transparent
public import CatLib.TensorCategory.Distinguished.BraidedRadford

/-! # A factorizable finite-dimensional Hopf algebra is unimodular
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra QuasitriangularStructure
open scoped RingTheory.LinearMap ModuleCat
local notation "L" => regular k H
variable (q : QuasitriangularStructure k H)

open IntegralPairing
local notation "ε₀" => Bialgebra.counitAlgHom k H
local notation "χ" => distinguishedCharacter k H

/-- Apply the categorical Radford formula to the integral character.
Surjectivity of the first contraction of `R₂₁ R` detects the counit on
that character. The field is arbitrary. -/
theorem distinguishedCharacter_of_factorizable (hq : q.IsFactorizable) : (χ) = (ε₀) := by
  let := CatLib.FiniteModuleRep.finiteRigid (k := k) (H := H)
  let := finiteTensorCategory (finite_antipode_bijective k H)
  let := braidedCategory q
  have h := (Radford.distinguished_centralizes k (distinguished_ofCharacter k H) (L)).symm
  ext a
  have e := (centralizes_regular_iff k H q (ofCharacter (χ)) hq).mp h a (1 : k)
  change (χ) a * 1 = (ε₀) a * 1 at e
  simpa using e

theorem unimodular_of_factorizable (hq : q.IsFactorizable) :
    HasCoincidentIntegrals (ε₀) :=
  (unimodular_iff_character k H).mpr (distinguishedCharacter_of_factorizable k H q hq)

end CatLib.FiniteModuleRep
