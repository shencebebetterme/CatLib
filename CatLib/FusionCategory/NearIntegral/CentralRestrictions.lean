/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:07:48 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Restriction
public import CatLib.FusionCategory.NearIntegral.Divisibility

/-! # Central restriction and commutativity in a near-integral category -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
open Spectrum
include h

theorem full_iff_centralizer_dominant (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (E : ClosedSimpleClasses ℂ (Center C)) :
    FullOn E.property ↔ IsDominant (E.centralizer.property.ι ⋙ Center.forget C) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨m,e⟩ := h.mass_dvd_kappa irr
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr (e.trans (mul_comm _ m))
  refine ⟨fun full => ?_,fullOn_of_dominant_centralizer E⟩
  have miss := (W.full_iff E h).mp full
  obtain ⟨S,s⟩ := h
  exact W.dominant_centralizer_of_missing s E miss

/-- A sufficient condition for Proposition 4.4, in every rank. -/
theorem commutative_of_scalar {X Y : Center C} [Simple X] [Simple Y]
    (f : ρ.rep ⟶ X.1) [Mono f] (g : ρ.rep ⟶ Y.1) [Mono g]
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (cen : HasScalarDoubleBraiding ℂ X Y) :
    IsMulCommutative (GrothendieckRing C) := by
  have pos : 0 < κ := by
    by_contra! zero
    apply irr
    refine ⟨2*N, ?_⟩
    rw [h.global_real,h.fp_square,Nat.eq_zero_of_le_zero zero,Nat.cast_zero,zero_mul,
      add_zero,Int.cast_mul,Int.cast_ofNat,two_mul]
  obtain ⟨b⟩ := h.braiding_of_scalar f g pos cen
  exact h.commutative_of_central_lifts fun i _ =>
    ⟨(Center.ofBraided C).obj i.rep,⟨Iso.refl _⟩⟩

end CatLib.IsNearIntegralAt
