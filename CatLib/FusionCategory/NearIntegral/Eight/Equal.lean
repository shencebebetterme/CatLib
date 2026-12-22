/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:02:30 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Fixed

/-! # Four invertibles and a unique simple of dimension three -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 18000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 180
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency true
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

local notation "U" => centralInductionObj ℂ (𝟙_ C)

local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C:=C)
local notation "S" => inducedUnitSupport (C:=C)

namespace Eight
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1

local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "T" => univ.erase ρ
local notation "R" => (univ.erase ρ).erase (fusionUnitClass (C:=C) ℂ)
variable {p}


open Pattern
variable (A : Sorted (ρ:=ρ))
omit [Fintype (SimpleClass (Center C))]

include h in
theorem equal_dimensions (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (dims : A.labels.map (n) = [1,1,1,2,2,3]) : IsMulCommutative (K) := by
  let : Nonempty (I) := ⟨ρ⟩
  have cn (d : ℤ) := count h A d
  have c1 : ((T).filter (fun i => n i = 1)).card = 4 := by
    have z := cn 1
    rw [dims] at z
    exact_mod_cast (z.trans (by decide : _ = (4:ℤ)))
  have c2 : ((T).filter (fun i => n i = 2)).card = 2 := by
    have z := cn 2
    rw [dims] at z
    exact_mod_cast (z.trans (by decide : _ = (2:ℤ)))
  have c3 : ((T).filter (fun i => n i = 3)).card = 1 := by
    have z := cn 3
    rw [dims] at z
    exact_mod_cast (z.trans (by decide : _ = (1:ℤ)))
  have four : Nat.card (Skeleton C)ˣ = 4 := by
    rw [h.unit_count irr,← c1]
    congr 1
    apply filter_congr
    intro i hi
    have ni := (mem_erase.mp hi).1
    refine ⟨fun a => ?_,Data.inv h i ni⟩
    have e := (h.fusion_natural ni).symm.trans (fusionFPDim_rep_of_invertible ℂ i a)
    dsimp only
    exact_mod_cast e
  have ab := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) four
  obtain ⟨j,mj,dj,fix⟩ := fixed h 3 c3
  let exc := (T).filter (fun i => n i = 2)
  have cases (i : I) (hi : i ∉ exc) : i = ρ ∨ i = j ∨ i ∈ T ∧ n i = 1 := by
    by_cases ni : i = ρ
    · exact .inl ni
    have mi : i ∈ T := by simp [ni]
    by_cases ui : i = u
    · exact .inr (.inr ⟨mi,ui.symm ▸ (unit_data h).2⟩)
    have e : n i ∈ A.labels.map (n) := List.mem_map.mpr ⟨i,(A.member _).mpr ⟨ui,ni⟩,rfl⟩
    rw [dims] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    have no : n i ≠ 2 := fun k => hi (mem_filter.mpr ⟨mi,k⟩)
    have eq : n i = 1 ∨ n i = 3 := by tauto
    rcases eq with a|a
    · exact .inr (.inr ⟨mi,a⟩)
    exact .inr (.inl (card_le_one.mp c3.le i (mem_filter.mpr ⟨mi,a⟩) j (mem_filter.mpr ⟨mj,dj⟩)))
  let E := grothendieckFusionEquiv (C := C) ℂ
  let B := fusionBasedRingData (C := C) ℂ
  have comm (i k : I) (a : i ∉ exc) (b : k ∉ exc) : of i.rep * of k.rep = of k.rep * of i.rep := by
    rcases cases i a with ei|ei|⟨mi,di⟩
    · rw [ei,h.exceptional_commutes]
    · rw [ei]
      rcases cases k b with ek|ek|⟨mk,dk⟩
      · rw [ek,h.exceptional_commutes]
      · rw [ek]
      · exact (fix _ mk dk).2.trans (fix _ mk dk).1.symm
    rcases cases k b with ek|ek|⟨mk,dk⟩
    · rw [ek,h.exceptional_commutes]
    · rw [ek]
      exact (fix _ mi di).1.trans (fix _ mi di).2.symm
    let g := ((isTensorInvertible_iff_isUnit i.rep).mp (Data.inv h _ (mem_erase.mp mi).1 di)).unit
    let l := ((isTensorInvertible_iff_isUnit k.rep).mp (Data.inv h _ (mem_erase.mp mk).1 dk)).unit
    have t : toSkeleton (i.rep ⊗ k.rep) = toSkeleton (k.rep ⊗ i.rep) := by
      rw [Skeleton.toSkeleton_tensorObj,Skeleton.toSkeleton_tensorObj]
      exact congrArg Units.val (ab.is_comm.comm g l)
    rw [← of_tensor,← of_tensor]
    exact of_iso (toSkeleton_eq_toSkeleton_iff.mp t).some
  have r : IsMulCommutative (fusionMatrixAlgebra (C := C) ℂ) := by
    apply B.commutative_of_two_exceptions (fusionBasedRingData_isFusion ℂ).2 exc c2.le
    intro i hi j hj
    have t := congrArg E (comm _ _ hi hj)
    simp only [E,map_mul,grothendieckFusionEquiv_of,fusionObjectClass_rep] at t
    exact t
  refine ⟨⟨fun a b => E.injective ?_⟩⟩
  rw [map_mul,map_mul,r.is_comm.comm]

end Eight

end CatLib.IsNearIntegralAt
