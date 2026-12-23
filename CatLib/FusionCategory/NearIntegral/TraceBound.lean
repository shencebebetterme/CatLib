/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:14:10 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.CentralIndex
public import CatLib.FusionCategory.NearIntegral.TraceTest

/-! # An arithmetic bound on all multiplicities in central induction -/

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
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)




namespace Spectrum

def traceBound (mass m : ℤ) : ℕ :=
  Int.gcd mass (m^2 * ∏ k ∈ boundedCandidates (m^2*mass), (m^2*mass-k))

set_option maxHeartbeats 5000000 in
theorem small_bounds : traceBound 12 1 = 2 ∧ traceBound 21 1 = 3 ∧
    traceBound 50 1 = 2 ∧ traceBound 30 2 = 2 ∧ traceBound 24 3 = 3 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem reduced_bounds : candidates 108 = {3,21} ∧ boundedCandidates 108 = {3} ∧
    traceBound 108 1 = 3 ∧ traceBound 27 2 = 3 := by decide +kernel

end Spectrum

open Spectrum
include h

/-- If a simple of the center occurs more than once in the induction of
the unit, its squared multiplicity is bounded by the trace test gcd. -/
theorem repeated_trace_bound (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (b : L) (v : 1 < vacuum b) :
    vacuum b ^ 2 ≤ traceBound N m := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  exact h.vacuum_sq_le_gcd irr _ (W.filtered_mass h) b v

omit [Fintype (SimpleClass (Center C))] in
/-- The trace test suffices up to gcd three for commutativity. -/
theorem commutative_of_trace_bound (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (small : traceBound N m < 4) :
    IsMulCommutative (GrothendieckRing C) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  exact h.commutative_of_small_gcd irr _ (W.filtered_mass h) small

omit [Fintype (SimpleClass (Center C))] in
theorem commutative_of_squarefree_bound (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (small : Int.gcd N (m^2) < 4) :
    IsMulCommutative (GrothendieckRing C) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  obtain ⟨f,e⟩ := W.mass h sf
  exact h.commutative_of_small_gcd irr _ ⟨f,e.symm⟩ small

end CatLib.IsNearIntegralAt
