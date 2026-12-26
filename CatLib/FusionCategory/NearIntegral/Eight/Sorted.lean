/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:50:15 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Profile
public import CatLib.FusionCategory.NearIntegral.Eight.Dimensions

/-! # Passing from simple classes to the finite list of dimension vectors -/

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


namespace Pattern
variable (P : Pattern (ρ:=ρ) p)

def swap : Pattern (ρ:=ρ) p :=
  ⟨P.pair,P.i,P.k,P.j,P.ξ,P.χ,P.two,P.col,P.row,P.ka,P.kb,P.ja,P.jb,P.jk.symm,
    P.rest.trans (pair_comm _ _),P.t,P.c,P.b,P.tp,P.cp,P.bp,P.td,P.cd,P.bd,
    P.ti,P.ck,P.bj,P.Y,P.mass,P.central,P.bound⟩

def sizes : Sizes := ⟨N,P.t,P.b,P.c⟩
end Pattern

structure Sorted where
  labels : List (SimpleClass C)
  perm : labels.Perm (R).toList
  sort : (labels.map (n)).Pairwise (· ≤ ·)
  len : labels.length = 6

omit [Fintype (SimpleClass (Center C))] in
theorem sorted (rank : Nat.card (I) = 8) (hu : (u) ≠ ρ) : Nonempty (Sorted (ρ:=ρ)) := by
  let xs := (R).toList
  let le := fun i j : I => decide (n i ≤ n j)
  have perm := List.mergeSort_perm xs le
  refine ⟨⟨_,perm,List.pairwise_map.mpr ?_,?_⟩⟩
  · have t := List.pairwise_mergeSort (le:=le)
      (fun i j k => by simp only [le,decide_eq_true_eq]; exact le_trans)
      (fun i j => by simpa [le] using le_total (n i) (n j)) xs
    simpa only [le,decide_eq_true_eq] using t
  · rw [perm.length_eq]
    unfold xs
    rw [length_toList,card_erase_of_mem (mem_erase.mpr ⟨hu,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_univ,← Nat.card_eq_fintype_card,rank]

namespace Sorted
variable (A : Sorted (ρ:=ρ))

omit [Fintype (SimpleClass (Center C))] in
theorem member (l) : l ∈ A.labels ↔ l ≠ (u) ∧ l ≠ ρ := by
  rw [A.perm.mem_iff]
  simp only [mem_toList,mem_erase,mem_univ,and_true]

omit [Fintype (SimpleClass (Center C))] in
theorem weight_eq (f : I → ℤ) : weight f A.labels = ∑ i ∈ R, f i :=
  (A.perm.map f).sum_eq.trans (sum_map_toList _ _)

include h in
theorem possibilities_mem (P : Pattern (ρ:=ρ) p) (hs : p.IsSpherical) (bc : P.c ≤ P.b) :
    (P.sizes, A.labels.map (n)) ∈ possibilities := by
  obtain ⟨hu,du⟩ := Pattern.unit_data h
  have low (i) (hi : i ∈ A.labels) : 1 ≤ n i := by
    have z := fusionFPDim_rep_pos ℂ i
    rw [h.fusion_natural ((A.member _).mp hi).2] at z
    have : 0 < n i := by dsimp only; exact_mod_cast z
    omega
  have pos : ∀ d ∈ A.labels.map (n), 1 ≤ d := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact low i hi
  have size : weight (fun i => i*i) (A.labels.map (n)) = N-1 := by
    have w : weight (fun i => i*i) (A.labels.map (n)) = weight (fun i => n i ^ 2) A.labels := by
      simp [weight,Function.comp_def,sq]
    rw [w,A.weight_eq,← sum_erase_add (T) _ (mem_erase.mpr ⟨hu,mem_univ _⟩),du]
    ring
  have lo := dim_bound _ 1 (by norm_num) pos
  rw [List.length_map,A.len,size] at lo
  have t := dims_complete _ 1 (by norm_num) pos A.sort
  rw [List.length_map,A.len,size] at t
  exact List.mem_flatMap.mpr ⟨P.sizes,Sizes.complete (by omega)
    P.tp P.cp bc P.td P.bd P.cd (P.total hs),List.mem_map.mpr ⟨_,t,rfl⟩⟩

end Sorted
end Eight

end CatLib.IsNearIntegralAt
