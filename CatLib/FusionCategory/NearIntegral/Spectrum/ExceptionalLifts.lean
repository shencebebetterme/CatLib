/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:11:16 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Oriented
public import CatLib.FusionCategory.NearIntegral.Spectrum.Quotient

/-! # Central lifts of the exceptional object from the discriminant -/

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


local notation "J" => fun i : L => m*A i-B i
include h

/-- The signed mixed moment of the two exceptional multiplicities.
The negative terms are exactly the objects supported on ρ. -/
theorem mixed_total : ∑ i : L, J i * B i = -2*N := by
  have q := congrArg W.σ (W.induced ρ)
  simp only [map_sum,map_mul,map_natCast] at q
  have w : ∑ i : L, E i * (B i : ℂ) = G * W.σ x := by
    simp only [Int.cast_natCast,mul_assoc,← mul_sum,q]
    rw [← map_sum]
    change D z * (W.σ G * W.σ x) = _
    rw [W.quotient,← mul_assoc,div_mul_cancel₀ _ ((map_ne_zero W.σ).mpr
      (sphericalGlobalDimension_ne_zero p W.hs))]
  apply (W.independent (a:=∑ i : L, A i * B i) (c:=m*N^2) (b:=∑ i : L, J i * B i)
    (d:= -2*N) ?_).2
  simp_rw [W.decomp_move h] at w
  rw [Int.cast_sum,Int.cast_sum,sum_mul,← sum_add_distrib]
  calc
    _ = ∑ i : L, ((A i : ℂ) + (J i : ℂ)*x) * (B i : ℂ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Int.cast_mul,Int.cast_mul]
      ring
    _ = _ := by
      rw [w,h.pivotal_global]
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat]
      linear_combination (N : ℂ)*W.swap + x*W.prod

/-- The exceptional part alone contributes at least twice the ordinary
global dimension to the square sum of induction multiplicities. -/
theorem pure_lower :
    2*N ≤ ∑ i : L, if A i = 0 then B i ^ 2 else 0 := by
  have w := W.mixed_total h
  rw [show 2*N = -(∑ i : L, J i * B i) by rw [w]; ring,← sum_neg_distrib]
  obtain ⟨π,s⟩ := W.signed
  apply sum_le_sum
  intro i _
  split_ifs with a
  · dsimp only
    rw [show ordinaryMass ρ i.rep.1 = 0 from a]
    simp [sq]
  · have z := (W.pair_of_pos h i _ (s i) (lt_of_le_of_ne (ordinary_nonneg i) (Ne.symm a))).2
    rw [show J i = _ from z]
    exact neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

theorem pure_one (sf : Squarefree (N*(m^2*N+4))) (i : L) (a : A i = 0) :
    coeff i ρ = 1 := by
  have un := Int.isUnit_iff.mp (sf (B i) (by rw [← sq]; exact W.pure_dvd h i a))
  dsimp only at un
  omega

theorem pure_lift (sf : Squarefree (N*(m^2*N+4))) (i : L) (a : A i = 0) :
    Nonempty (ρ.rep ≅ i.rep.1) := by
  have one := W.pure_one h sf i a
  have q := hom_finrank_map_eq_sum_simples ℂ (𝟭 C) i.rep.1 i.rep.1
  dsimp only [Functor.id_obj] at q
  have t : Module.finrank ℂ (i.rep.1 ⟶ i.rep.1) = 1 := by
    rw [q,sum_eq_single_of_mem ρ (mem_univ _)]
    · rw [← simple_hom_finrank_swap ℂ ρ.rep,show Module.finrank ℂ (ρ.rep ⟶ i.rep.1) = 1 from one]
    · intro j _ ne
      have z : coeff i j = 0 := of_not_not fun e => (positive_mass h ne e).ne' a
      rw [show Module.finrank ℂ (j.rep ⟶ i.rep.1) = 0 from z,zero_mul]
  have := (IsMultifusionCategory.semisimple (k:=ℂ) i.rep.1).simple_of_end_finrank_one ℂ t
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (ρ.rep ⟶ i.rep.1) from show 0 < coeff i ρ by rw [one]; exact Nat.one_pos)
  let := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

end Column
end Spectrum
end CatLib.IsNearIntegralAt
