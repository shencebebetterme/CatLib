/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:14:27 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.LocalMoment
public import CatLib.FusionCategory.NearIntegral.Spectrum.Envelope

/-! # The two orientations of a local trace moment -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1100000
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
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ

namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
include W


local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep

local notation "J" => fun i : L => m*A i-B i
local notation "M" => m^2*N

include h

omit W [Fintype (SimpleClass (Center C))] in
theorem positive_mass {i : L} {y : I} (hy : y ≠ ρ) (e : coeff i y ≠ 0) :
    0 < A i := by
  have w := fusionFPDim_rep_pos ℂ y
  rw [h.fusion_natural hy] at w
  have ny : 0 < n y := by dsimp only; exact_mod_cast w
  exact sum_pos' (fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    ⟨y,mem_erase.mpr ⟨hy,mem_univ _⟩,
     mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero e)) ny⟩

private theorem shifted_projected (sat : (F : ℤ) = m^2) (y : I) (hy : y ≠ ρ) :
    ∑ i : L, E i * (K i : ℂ) * coeff i y = G * (n y : ℂ) * F := by
  have t : pivotalDimension ℂ p y.rep = (n y : ℂ) := by
    simp [h.pivotal_dimension p hy,h.fusion_natural hy]
  have q (i : L) : E i * (K i : ℂ) * coeff i y =
      (E i ^ 2 / D i - D i - F * E i) * coeff i y + 2*(D i * coeff i y) +
        ((F:ℂ)-2)*(E i * coeff i y) := by
    by_cases e : coeff i y = 0
    · simp only [e, Nat.cast_zero, mul_zero, add_zero]
    rw [← (W.trace_eq h i (positive_mass h hy e)).1]
    have nd := W.nz i
    have nz := W.nz z
    have ns := (map_ne_zero W.σ).mpr nd
    field_simp
    ring
  simp_rw [q]
  rw [sum_add_distrib,sum_add_distrib,W.projected h sat,← mul_sum,← mul_sum,
    W.induced y,W.moved_induced h y hy,t]
  ring

/-- The moment holds separately with the two exceptional multiplicities
b and ma − b as weights, instead of just with their sum. -/
theorem oriented (sat : (F : ℤ) = m^2) (y : I) (hy : y ≠ ρ) :
    (∑ i : L, J i * K i * (coeff i y : ℤ)) = m*(M)*n y ∧
    (∑ i : L, B i * K i * (coeff i y : ℤ)) = m*(M)*n y := by
  have e : (∑ i : L, J i * K i * (coeff i y : ℤ)) = m*(M)*n y := by
    refine (W.independent (a := ∑ i : L, A i * K i * (coeff i y : ℤ))
      (c := 2*m^2*N*n y) ?_).2
    rw [← sat]
    simp only [Int.cast_sum, Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    rw [sum_mul,← sum_add_distrib]
    have rr := W.shifted_projected h sat y hy
    rw [h.pivotal_global,h.pivotal_quadratic,show (κ : ℂ) = m*(N : ℂ) by exact_mod_cast W.k] at rr
    simp_rw [W.decomp_move h] at rr
    refine Eq.trans (b := ∑ i : L, ((A i : ℂ) + (J i : ℂ)*x)*(K i : ℂ)*coeff i y)
      (sum_congr rfl fun i _ => by ring) ?_
    rw [rr]
    push_cast
    ring
  refine ⟨e,?_⟩
  dsimp only at e
  simp_rw [sub_mul, mul_assoc m] at e
  rw [sum_sub_distrib,← mul_sum,W.regular h sat y hy] at e
  linear_combination -e

end Column
end Spectrum
end CatLib.IsNearIntegralAt
