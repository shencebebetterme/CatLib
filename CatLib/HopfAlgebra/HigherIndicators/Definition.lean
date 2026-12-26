/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:37:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.Power
public import CatLib.HopfAlgebra.QuasiRep.Maschke

/-! # Characters, normalized integrals and higher indicators

The field, the algebra and its representation can live in distinct universes.
These definitions do not require either finite-dimensionality or characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open WithConv Module

section
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [IsSemisimpleRing H]
local notation "ε" => Bialgebra.counitAlgHom k H

/-- A left integral with counit one. -/
def integral : H := (exists_normalized_leftIntegral_of_isSemisimpleRing (ε)).choose

local notation "I₀" => integral k H

theorem integral_mem : (I₀) ∈ leftIntegrals (ε) :=
  (exists_normalized_leftIntegral_of_isSemisimpleRing (ε)).choose_spec.1

theorem integral_norm : (ε) (I₀) = 1 :=
  (exists_normalized_leftIntegral_of_isSemisimpleRing (ε)).choose_spec.2

end

variable (k : Type*) {H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)

/-- The trace character in the convolution algebra. -/
def character : WithConv (Module.Dual k H) := toConv (LinearMap.trace k V ∘ₗ π.toLinearMap)

/-- Evaluate the character on the Sweedler power of the normalized integral. -/
def indicator [IsSemisimpleRing H] (n : ℕ) : k :=
  (character k π).ofConv (HopfIndicator.power k H n (integral k H))

end CatLib.HigherIndicator
