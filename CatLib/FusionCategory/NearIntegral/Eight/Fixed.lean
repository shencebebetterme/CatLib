/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:54:10 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Candidate
public import CatLib.FusionCategory.NearIntegral.RankSeven

/-! # Unique dimensions give fixed points for invertible translations -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 12000
set_option maxHeartbeats 300000
set_option maxRecDepth 180
set_option synthInstance.maxSize 128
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
theorem count (d : ℤ) :
    (((T).filter (fun i => n i = d)).card : ℤ) =
      weight (fun a => if a = d then 1 else 0) (A.labels.map (n)) + (if 1 = d then 1 else 0) := by
  let : Nonempty (I) := ⟨ρ⟩
  have m := A.weight_eq (fun i => if n i = d then (1:ℤ) else 0)
  have e : weight (fun a => if a = d then 1 else 0) (A.labels.map (n)) =
      ∑ i ∈ R, if n i = d then (1:ℤ) else 0 := by
    simpa only [weight,List.map_map,Function.comp_def] using m
  rw [e,← (show (∑ i ∈ T, if n i = d then (1:ℤ) else 0) =
    (((T).filter (fun i => n i = d)).card : ℤ) by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one])]
  obtain ⟨hu,du⟩ := unit_data h
  rw [← sum_erase_add _ _ (show u ∈ T by simp [hu]),du]

include h in
theorem fixed (d : ℤ) (size : ((T).filter (fun i => n i = d)).card = 1) :
    ∃ j ∈ T, n j = d ∧ ∀ g ∈ T, n g = 1 →
      of g.rep * of j.rep = of j.rep ∧ of j.rep * of g.rep = of j.rep := by
  let : Nonempty (I) := ⟨ρ⟩
  obtain ⟨j,e⟩ := card_eq_one.mp size
  have v := mem_filter.mp (show j ∈ (T).filter (fun i => n i = d) by simp [e])
  have uniq (l : I) (h' : l ≠ ρ) (eq : fusionFPDim ℂ l.rep = fusionFPDim ℂ j.rep) : l = j := by
    apply mem_singleton.mp
    rw [← e]
    have a := h.fusion_natural (mem_erase.mp v.1).1
    rw [h.fusion_natural h',a] at eq
    exact mem_filter.mpr ⟨by simp [h'],(show n l = n j by dsimp only; exact_mod_cast eq).trans v.2⟩
  refine ⟨j,v.1,v.2,fun g hg dg => ?_⟩
  let inv := Data.inv h _ (mem_erase.mp hg).1 dg
  let := inv.isEquivalence_tensorLeft
  let := inv.isEquivalence_tensorRight
  have fp := fusionFPDim_rep_of_invertible ℂ g inv
  have simple (i k : I) (hi : i ≠ ρ) (hk : k ≠ ρ) [Simple (i.rep ⊗ k.rep)]
      (w : fusionFPDim ℂ (i.rep ⊗ k.rep) = fusionFPDim ℂ j.rep) :
      of i.rep * of k.rep = of j.rep := by
    let l := SimpleClass.of (i.rep ⊗ k.rep)
    let q : l.rep ≅ i.rep ⊗ k.rep := SimpleClass.repOfIso _
    have nz : fusionMultiplicity ℂ i.rep k.rep l.rep ≠ 0 := Nat.ne_of_gt
      (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨q.hom,fun z => id_nonzero l.rep
        (by rw [← q.hom_inv_id,z,zero_comp])⟩)
    have nl : l ≠ ρ := fun t => hk (((h.product_grade i k l nz).1 hi).mp t)
    have r := uniq l nl ((fusionFPDim_iso ℂ q).trans w)
    rw [← of_tensor,← of_iso q,r]
  let : Simple (g.rep ⊗ j.rep) := simple_obj (tensorLeft g.rep) j.rep
  let : Simple (j.rep ⊗ g.rep) := simple_obj (tensorRight g.rep) j.rep
  exact ⟨simple g j (mem_erase.mp hg).1 (mem_erase.mp v.1).1
      (by rw [fusionFPDim_tensor,fp,one_mul]),
    simple j g (mem_erase.mp v.1).1 (mem_erase.mp hg).1
      (by rw [fusionFPDim_tensor,fp,mul_one])⟩

end Eight

end CatLib.IsNearIntegralAt
