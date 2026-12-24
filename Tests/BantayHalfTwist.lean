/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:23:22 +08:00
-/
import papers.P2000_Bantay_VerlindeGeneralizations.Main

/-! # Independence of the roots in Bantay's four half-turn formula -/

open CategoryTheory CatLib CatLib.FusionCenter
open scoped Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "D" => (∑ i : L, ribbonSimpleDimension r i ^ 2)

include hm

-- Two independent normalizations, including different signs of δ,
-- give the same twisted dimension.
example {δ ε ζ ξ : ℂ} (hδ : δ ^ 2 = D) (hε : ε ^ 2 = D)
    (hζ : ζ ^ 3 = ribbonGaussSum r / δ) (hξ : ξ ^ 3 = ribbonGaussSum r / ε)
    (u v : L → ℂ) (hu : ∀ i, u i ^ 2 = twistScalar ℂ r i / ζ)
    (hv : ∀ i, v i ^ 2 = twistScalar ℂ r i / ξ) :
    fourHalfTwistedDimension r δ ζ u = fourHalfTwistedDimension r ε ξ v := by
  rw [← torus_involution_twisted_dimension r hm hδ hζ u hu,
    ← torus_involution_twisted_dimension r hm hε hξ v hv,
    torus_involution_trace r hm hδ, torus_involution_trace r hm hε]

#print axioms twistColumn_phase
#print axioms indicator_twistColumn
#print axioms sMatrix_bilinear_sum
#print axioms halfLambdaVacuum
#print axioms halfLambdaVacuum_sq
#print axioms fourHalfTwistedDimension
#print axioms torus_involution_twisted_dimension
#print axioms exists_fourHalfTwistedDimension
