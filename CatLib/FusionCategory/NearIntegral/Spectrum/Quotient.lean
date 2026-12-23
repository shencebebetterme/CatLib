/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:08:26 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Exact
public import CatLib.FusionCategory.NearIntegral.RepeatedDivisibility

/-! # Trace and norm of the global dimension divided by a central simple dimension -/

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

omit W [Fintype (SimpleClass (Center C))] in
private theorem quotient_aux {d e g : ℂ} {a t nn : ℤ} (hd : d ≠ 0) (he : e ≠ 0)
    (ha : 0 < a) (h₁ : (nn : ℂ)*(d+e) = g*a) (h₂ : e/d+d/e-2 = (t : ℂ)) :
    g/d + g/e = (nn : ℂ)*(t+4)/a ∧
      g/d * (g/e) = (nn : ℂ)^2*(t+4)/(a : ℂ)^2 := by
  have na : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [← h₂,show g = (nn : ℂ)*(d+e)/a from ((div_eq_iff na).mpr h₁).symm]
  constructor <;> field_simp <;> ring

include h

/-- Both conjugates of G/dᵢ are algebraic integers. The trace and
norm force divisibilities involving the ordinary mass and the column trace. -/
theorem quotient_dvd (i : L) (a : 0 < A i) :
    A i ∣ N * (K i + 4) ∧ A i ^ 2 ∣ N ^ 2 * (K i + 4) := by
  have nd := W.nz i
  have ne : E i ≠ 0 := mul_ne_zero (W.nz z) ((map_ne_zero W.σ).mpr nd)
  obtain ⟨s,t⟩ := quotient_aux nd ne a (W.dimension_sum h i) (W.trace_eq h i a).1
  have l := quotient_integral p W.hs i
  obtain ⟨π,q⟩ := W.signed
  have right : IsIntegral ℤ (G / (D z * W.σ (D i))) := by
    have e := quotient_integral p W.hs (π i)
    rcases q i with eq|eq
    · rw [eq]; exact e
    · rw [eq,div_neg]; exact e.neg
  constructor
  · apply dvd_cast a.ne'
    rw [Int.cast_mul,Int.cast_add,Int.cast_ofNat,← s]
    exact l.add right
  · apply dvd_cast (pow_ne_zero _ a.ne')
    rw [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_pow,Int.cast_pow,← t]
    exact l.mul right

/-- For a pure exceptional object bᵢρ, bᵢ² divides the discriminant
of the quadratic satisfied by the dimension of ρ. -/
theorem pure_dvd (i : L) (a : A i = 0) :
    B i ^ 2 ∣ N * (m^2*N+4) := by
  have t := quotient_integral p W.hs i
  have nd := W.nz i
  have e : D i = B i * x := by rw [show D i = _ from decomp h p i,a]; simp
  change IsIntegral ℤ (G / D i) at t
  rw [e] at nd t
  obtain ⟨nb,nx⟩ := mul_ne_zero_iff.mp nd
  have b : B i ≠ 0 := by exact_mod_cast nb
  have d : G = x * (x - W.σ x) := by
    rw [h.pivotal_global]
    linear_combination W.prod
  have v : (x - W.σ x)^2 = (N : ℂ)*(m^2*(N : ℂ)+4) := by
    linear_combination (x + W.σ x + (m : ℂ)*N)*W.swap - 4*W.prod
  rw [d] at t
  apply dvd_cast (pow_ne_zero _ b)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_ofNat]
  rw [← v,← div_pow]
  convert t.pow 2 using 2
  field_simp

end Column
end Spectrum
end CatLib.IsNearIntegralAt
