/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:48:36 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.Parameters

/-! # Rank five with four invertible objects

The nonintegral possibilities are constrained to the near-group
rules C₄+4 and V₄+4. This is the order-four case of S. Palcoux,
hexagon 2611.00986v3, §7.2. The argument works in arbitrary universes
and needs neither a braiding nor a chosen pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open ClosedSimpleClasses IsNearIntegralAt IsNearIntegralAt.Spectrum
open IsNearIntegralAt.Spectrum.Column InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
open FusionTable FourInvertibles

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5)
  (unitOrder : Nat.card (Skeleton C)ˣ = 4)
  (ni : ¬ IsIntegralFusion (C:=C) ℂ)
include rank unitOrder ni

theorem near_group_four_cases :
    Relabels (categoryRule ℂ C) (RankFive.table .nearGroupC4) ∨
    Relabels (categoryRule ℂ C) (RankFive.table .nearGroupKlein) := by
  obtain ⟨ρ,mem⟩ := near_of_four rank (invertibles ℂ C) (pointed_order.trans unitOrder)
  have h : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  have irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ :=
    fun wi => ni (integral_of_weak_four rank unitOrder wi)
  apply catalog rank mem unitOrder
  let := SimpleClass.fintype ℂ (Center C)
  have dv := h.mass_dvd_kappa irr
  rw [mass mem rank] at dv
  obtain ⟨a,eq⟩ : 4 ∣ fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep := by exact_mod_cast dv
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column (m:=(a:ℤ)) h hs irr (by
    rw [mass mem rank,eq,mul_comm (a:ℤ)]
    push_cast
    rfl)
  have one := multiplier mem unitOrder rank irr W
  rw [eq,one,mul_one]

theorem near_group_four :
    ∃ m : Model, Relabels (categoryRule ℂ C) (RankFive.table m) := by
  rcases near_group_four_cases rank unitOrder ni with h|h
  · exact ⟨.nearGroupC4,h⟩
  · exact ⟨.nearGroupKlein,h⟩

end CatLib.RankFive
