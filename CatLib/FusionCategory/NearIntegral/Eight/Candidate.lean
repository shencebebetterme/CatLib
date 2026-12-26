/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:53:39 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Orthogonality

/-! # Applying the central object test to both ordinary character rows -/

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


open scoped ComplexConjugate
open Pattern

namespace Data
variable {P : Pattern (ρ:=ρ) p} (W : Data P)

variable (A : Sorted (ρ:=ρ))

theorem label_sum (f : Label → ℤ) :
    weight f (A.labels.map W.label) = ∑ i ∈ R, f (W.label i) := by
  simpa only [weight,List.map_map,Function.comp_def] using A.weight_eq (fun i => f (W.label i))

include h in
theorem zero : P.y (u) = 0 := by
  obtain ⟨hu,du⟩ := unit_data h
  have t := P.bound _ hu
  unfold y
  dsimp only at du
  omega

include h in
theorem sum_value (a : I → ℤ) (φ : K →+* ℂ) (w : ∀ l, (a l : ℂ) = φ (of l.rep)) :
    φ P.ordinaryPart = ((∑ i ∈ R, a i * P.y i : ℤ) : ℂ) := by
  rw [ordinaryPart,map_sum,← sum_erase_add _ _ (mem_erase.mpr ⟨(unit_data h).1, mem_univ u⟩),
    zero h (P:=P),zero_smul,map_zero,add_zero,Int.cast_sum]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul,w,zsmul_eq_mul,map_mul,map_intCast,mul_comm]

include h in
theorem candidate (hs : p.IsSpherical) (bc : P.c ≤ P.b) (ne : P.b ≠ P.c) :
    (P.sizes,A.labels.map W.entry) = last := by
  let xs := A.labels.map W.label
  have eq : xs.map Label.e = A.labels.map W.entry := by unfold xs; rw [List.map_map]; rfl
  have tb := W.table h A hs bc ne
  rw [← eq] at tb
  have bound (l) (hl : l ∈ xs) : 0 ≤ l.y ∧ 2*l.y ≤ l.e.d := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    refine ⟨Int.natCast_nonneg _,?_⟩
    dsimp only [label,entry,y]
    exact_mod_cast P.bound _ ((A.member _).mp hi).2
  have mass : weight Label.dy xs = P.t := by
    unfold xs
    rw [W.label_sum,← P.mass,ordinaryMass,
      ← sum_erase_add _ _ (mem_erase.mpr ⟨(unit_data h).1, mem_univ u⟩)]
    change _ = _ + P.y (u) * _
    rw [zero h,zero_mul,add_zero]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have valid (l) (hl : l ∈ xs) : l.equation P.sizes (weight Label.py xs) (weight Label.qy xs) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    obtain ⟨nu,ni⟩ := (A.member _).mp hi
    have e := P.profile h hs i ni nu
    dsimp only at e
    rw [sum_value h _ _ W.va,sum_value h _ _ W.vb,← W.va,← W.vb,map_intCast,map_intCast] at e
    unfold xs Label.equation
    rw [W.label_sum,W.label_sum]
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℂ))
    dsimp only [Entry.res,label,entry,Label.py,Label.qy,sizes]
    simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat]
    exact e
  have q := survives _ _ tb bound mass valid
  rwa [enumeration,List.mem_singleton,eq] at q

end Data
end Eight

end CatLib.IsNearIntegralAt
