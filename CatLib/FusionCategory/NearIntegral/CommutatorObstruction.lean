/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:21:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.CommutatorTransfer
public import CatLib.FusionCategory.NearIntegral.RepeatedProfile
public import CatLib.FusionCategory.NearIntegral.RepeatedBounds

/-! # A dimension obstruction for nonzero commutators

Let the restricted induced unit act on a nonzero commutator by λ.
There must be a central ordinary class of dimension t with λt = vN
and multiplicities at most dᵢ/v for some v ≥ 2.
-/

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


set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

include h

theorem commutator_obstruction (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (a b : GrothendieckRing C) (ne : a*b ≠ b*a)
    (l : ℤ) (eq : averageUnit * (a*b-b*a) = l • (a*b-b*a)) :
    ∃ (v : ℕ) (Y : C), 1 < v ∧ v*v + 3 ≤ Nat.card (I) ∧
      (∀ i : I, i ≠ ρ → Nonempty (Y ⊗ i.rep ≅ i.rep ⊗ Y)) ∧
      (∀ i : I, i ≠ ρ → v * Module.finrank ℂ (i.rep ⟶ Y) ≤ fusionMultiplicity ℂ i.rep ρ.rep ρ.rep) ∧
      ordinaryMass ρ Y ∣ N ∧ l * ordinaryMass ρ Y = v * N := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨i,v,d⟩ := commutator_average p hs a b ne l eq
  obtain ⟨Y,c,w,m,t,_,_⟩ := h.repeated_profile irr i v
  refine ⟨vacuum i,Y,v,(h.repetition_bound irr i v).1,c,w,t,?_⟩
  have f : l * (coeff i ρ : ℤ) = vacuum i * (κ : ℤ) := by
    have e : (l : ℂ) * coeff i ρ = (vacuum i : ℂ) * κ := by
      apply mul_right_cancel₀ (sphericalGlobalDimension_ne_zero p hs)
      linear_combination (κ : ℂ) * d - (l : ℂ) * h.repeated_dimension p hs irr i v
    exact_mod_cast e
  have nz : (κ : ℤ) ≠ 0 := by
    intro z
    rw [z,zero_mul] at m
    exact (mul_pos (show (0:ℤ) < coeff i ρ by exact_mod_cast h.repeated_contains irr i v)
      h.mass_positive).ne m
  apply mul_left_cancel₀ nz
  linear_combination l * m + N * f

end CatLib.IsNearIntegralAt
