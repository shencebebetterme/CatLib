/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:43:33 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.OddExponent
public import CatLib.FusionCategory.NearIntegral.Spectrum.SquareCoefficient
public import CatLib.FusionCategory.NearIntegral.Squarefree

/-! # Central lifts at odd ordinary dimension with squarefree reduced discriminant -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 215000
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

theorem parameter_one_of_odd_squarefree (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (odd : Odd N) : m = 1 := by
  have om : Odd m := by
    by_contra bad
    obtain ⟨k,hk⟩ := Int.not_odd_iff_even.mp bad
    have v : IsUnit (2:ℤ) := sf 2 ⟨k^2*N+1,by rw [hk]; ring⟩
    norm_num [Int.isUnit_iff] at v
  have e := (h.odd_multiplicity irr (by rw [km]; exact om.mul odd)).1
  exact mul_right_cancel₀ h.mass_positive.ne' (km.symm.trans (e.trans (one_mul _).symm))

/-- Every ordinary simple admits a central lift. The square part of N is unrestricted. -/
theorem central_lifts_of_odd_squarefree (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (odd : Odd N)
    (i : I) (hi : i ≠ ρ) : ∃ Z : Center C, Nonempty (i.rep ≅ Z.1) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  obtain ⟨U,mem⟩ := id h
  have one := h.parameter_one_of_odd_squarefree irr km sf odd
  have mass := (W.square_coefficient_iff h mem).mp (W.square_coefficient h mem (W.extreme h sf))
  rw [(W.minimal h one).1,Nat.cast_one,mul_one,one,one_pow,one_mul] at mass
  exact h.central_lifts_of_dvd irr (dvd_of_eq mass) i hi

/-- Dong–Schopieray Proposition 4.4 for odd N and squarefree m²N+4. -/
theorem commutative_of_odd_squarefree (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (odd : Odd N) :
    IsMulCommutative (GrothendieckRing C) :=
  h.commutative_of_central_lifts (h.central_lifts_of_odd_squarefree irr km sf odd)

end CatLib.IsNearIntegralAt
