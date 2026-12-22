/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:43:55 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Column

/-! # A cubic moment for the Galois row -/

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


omit W [Fintype (SimpleClass (Center C))] in
theorem unit : D (u) = 1 := by
  change pivotalDimension ℂ p (u).rep.1 = _
  rw [← pivotalCharacter_of,of_iso (show (u).rep.1 ≅ 𝟙_ C from (Center.forget C).mapIso (fusionUnitClassRepIso ℂ))]
  rw [of_unit,map_one]

omit [Fintype (SimpleClass (Center C))] in
theorem nontrivial : D z ≠ 1 := by
  intro e
  have t := W.dim
  rw [e] at t
  have mp : (m : ℂ) ≠ 0 := by exact_mod_cast W.mp.ne'
  have zero : x = 0 := (mul_eq_zero.mp (show (m : ℂ)*x = 0 by linear_combination -t)).resolve_left mp
  exact W.ne (by rw [zero,map_zero])

omit W in
private theorem moment_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    (i : SimpleClass T) (ne : i ≠ fusionUnitClass ℂ) :
    (∑ j, ribbonSimpleDimension R j ^ 2) *
      (fusionMultiplicity ℂ i.rep i.rep (fusionDualClass ℂ i).rep : ℂ) =
      ∑ j, (R.sMatrix ℂ i j ^ 3 / ribbonSimpleDimension R j -
        R.sMatrix ℂ i j * ribbonSimpleDimension R j) := by
  have o := sMatrix_orthogonality R hm i (fusionUnitClass ℂ)
  simp only [ite_eq_right ne, sMatrix_move_dual_over ℂ R hm, sMatrix_vacuum,
    ribbonTrace_id_eq_ribbonSimpleDimension, ribbonSimpleDimension_dual_over ℂ R] at o
  rw [sum_sub_distrib,o,sub_zero, categorical_verlinde R hm i i (fusionDualClass ℂ i)]
  simp only [fusionDualClass_involutive ℂ _, pow_succ, pow_zero, one_mul]

theorem moment :
    G^2 * (fusionMultiplicity ℂ z.rep z.rep (fusionDualClass ℂ z).rep : ℂ) = ∑ i : L, ((E i)^3 / D i - E i * D i) := by
  have ne : z ≠ u := fun e => W.nontrivial (by rw [e]; exact unit (p:=p))
  have eq := moment_aux (r) (centerRibbon_isModular p W.hs) z ne
  rw [← W.square] at eq
  simpa only [W.row,W.dim_eq] using eq

end Column
end Spectrum
end CatLib.IsNearIntegralAt
