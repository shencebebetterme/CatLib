/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:06:48 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.PointedInduction

/-! # Commutativity for irrational near-group categories by central induction -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
    (pt : ∀ i : SimpleClass C, i ≠ ρ → IsTensorInvertible i.rep)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "V" => averageUnit (C := C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false

include h

theorem exceptional_commutes (i : I) :
    of ρ.rep * of i.rep = of i.rep * of ρ.rep := by
  by_cases hi : i = ρ
  · rw [hi]
  have l := h.basedRing.integral_left (fusionBasedRingData_isFusion ℂ).2 hi
  have r := h.basedRing.integral_right (fusionBasedRingData_isFusion ℂ).2 hi
  apply (grothendieckFusionEquiv ℂ).injective
  simp only [map_mul,grothendieckFusionEquiv_of,fusionObjectClass_rep]
  let B := fusionBasedRingData (C := C) ℂ
  change B.basis ρ * B.basis i = B.basis i * B.basis ρ
  have t : B.coeff ρ i ρ = B.coeff i ρ ρ := by exact_mod_cast r.trans l.symm
  rw [h.basedRing.exceptional_mul hi,h.basedRing.mul_exceptional hi,t]

include pt

theorem pointed_commutes (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) (i j : I) :
    of i.rep * of j.rep = of j.rep * of i.rep := by
  by_cases hi : i = ρ
  · rw [hi,h.exceptional_commutes]
  by_cases hu : i = u
  · rw [hu,of_iso (fusionUnitClassRepIso ℂ),of_unit,one_mul,mul_one]
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨Z,m,e⟩ := h.pointed_lift pt irr i hi hu
  have eq : of Z.1 * of j.rep = of j.rep * of Z.1 := by
    rw [← of_tensor,← of_tensor]
    exact of_iso (Z.2.β j.rep)
  rw [e,add_mul,mul_add,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h.exceptional_commutes,
    one_mul,mul_one,add_left_inj,add_right_inj] at eq
  exact eq

/-- Dong–Schopieray 4.4 when the complementary subcategory is pointed.
The hypothesis concerns the global FP dimension. There is no braiding or
unitarity assumption. -/
theorem commutative_of_pointed_complement (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    IsMulCommutative (GrothendieckRing C) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  have e (i : I) : LinearMap.mulLeft ℤ (of i.rep) = LinearMap.mulRight ℤ (of i.rep) := by
    apply (simpleBasis ℂ).ext
    intro j
    rw [simpleBasis_apply]
    exact h.pointed_commutes pt irr i j
  have f : LinearMap.mulLeft ℤ b = LinearMap.mulRight ℤ b := by
    apply (simpleBasis ℂ).ext
    intro i
    rw [simpleBasis_apply]
    exact (LinearMap.congr_fun (e i) b).symm
  exact (LinearMap.congr_fun f a).symm

end CatLib.IsNearIntegralAt
