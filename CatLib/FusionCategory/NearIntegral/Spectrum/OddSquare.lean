/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:47:42 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.OddExponent
public import CatLib.Modular.GaloisSquareIndicator

/-! # Self-dual central simples when κ is odd -/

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
include W h

local notation "T" => twistScalar ℂ (r)
local notation "J" => fun i : L => 2*B i-m*A i
local notation "R" => (x-W.σ x)
local notation "Q" => (N*(m^2*N+4) : ℤ)



theorem twist_square_swaps (odd : Odd (κ:ℤ)) (τ : ℂ ≃ₐ[ℚ] ℂ)
    (pow : ∀ i : L, τ (T i) = T i ^ 2) : τ (W.σ x) = x := by
  have e := congrArg τ (W.twist_first h).2
  have on' := (Int.odd_mul.mp (W.k ▸ odd : Odd (m*N))).2
  obtain ⟨one,sgn⟩ := W.odd_parameter h odd
  simp only [map_sum,map_mul,map_pow,map_intCast,map_neg,map_ofNat,map_sub,pow] at e
  rw [(W.twist_second h).2,h.ordinary_indicator p on',sgn,show (m:ℂ) = 1 by exact_mod_cast one] at e
  have f := congrArg τ W.swap
  simp only [map_add,map_mul,map_intCast] at f
  linear_combination -e / 4 + f / 2 - W.swap / 2

theorem twist_square_row (odd : Odd (κ:ℤ)) (τ : ℂ ≃ₐ[ℚ] ℂ)
    (pow : ∀ i : L, τ (T i) = T i ^ 2) (i : L) :
    τ ((r).sMatrix ℂ z i) = τ (ribbonSimpleDimension (r) z) * ribbonSimpleDimension (r) i := by
  rw [W.row,W.dim_eq,W.dim_eq,map_mul]
  congr 1
  rw [show D i = _ from decomp h p i]
  simp only [map_add,map_mul,map_intCast,W.twist_square_swaps h odd τ pow]

theorem odd_square (odd : Odd (κ:ℤ)) (i : L) :
    fusionMultiplicity ℂ z.rep z.rep i.rep =
      if Nonempty (i.rep ≅ (i.repᘁ : Center C)) then 1 else 0 := by
  obtain ⟨τ,tau⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos (r))
    (Nat.coprime_two_right.mpr (W.odd_level h odd))
  have pow (j : L) : τ (T j) = T j ^ 2 :=
    tau _ ((ribbonTwistLevel_dvd_iff (r) _).mp (dvd_refl _) j)
  exact galois_square_multiplicity (r) (centerRibbon_isModular p W.hs) z W.self_dual τ pow
    (W.twist_square_row h odd τ pow) i

end Column
end Spectrum
end CatLib.IsNearIntegralAt
