/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:58:44 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Squarefree
public import CatLib.FusionCategory.NearIntegral.Spectrum.Filter

/-! # A finite test for commutativity using only κ and the ordinary dimension -/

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

open Spectrum
namespace Spectrum

/-- A sufficient test for every simple of the ordinary subcategory to have
a central lift. Only integral arithmetic is required. -/
def traceTest (mass m : ℤ) : Prop :=
  IsCoprime mass (m^2 * ∏ k ∈ boundedCandidates (m^2*mass), (m^2*mass-k))

instance (mass m : ℤ) : Decidable (traceTest mass m) := by
  unfold traceTest
  exact decidable_of_iff (_ = 1) Int.isCoprime_iff_gcd_eq_one.symm

set_option maxHeartbeats 5000000 in
theorem examples : traceTest 16 1 ∧ traceTest 36 1 ∧ traceTest 49 2 := by
  decide +kernel

end Spectrum
include h

theorem central_lifts_of_traceTest (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (test : traceTest N m)
    (i : I) (hi : i ≠ ρ) : ∃ Z : Center C, Nonempty (i.rep ≅ Z.1) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  unfold traceTest at test
  exact h.central_lifts_of_dvd irr (test.dvd_of_dvd_mul_left (W.filtered_mass h)) i hi

/-- Proposition 4.4 whenever the intermediate traces pass the finite test. -/
theorem commutative_of_traceTest (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (test : traceTest N m) :
    IsMulCommutative (GrothendieckRing C) :=
  h.commutative_of_central_lifts (h.central_lifts_of_traceTest irr km test)

end CatLib.IsNearIntegralAt
