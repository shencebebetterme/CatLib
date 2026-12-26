/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:52:24 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Data

/-! # Putting the integral character rows into the bounded enumeration -/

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

omit [Fintype (SimpleClass (Center C))] in
include h in
theorem sum_ordinary (f : I → ℂ) (a : f (u) = 1) (z : f ρ = 0) :
    ∑ i, f i = (∑ i ∈ R, f i) + 1 := by
  rw [← sum_erase_add _ _ (mem_univ ρ),z,add_zero,
    ← sum_erase_add _ _ (mem_erase.mpr ⟨(unit_data h).1,mem_univ _⟩),a]

omit [Fintype (SimpleClass (Center C))] in
include h in
theorem norm (φ : K →+* ℂ) (a : I → ℤ) (w : ∀ i, (a i : ℂ) = φ (of i.rep))
    (z : φ (of ρ.rep) = 0) (b : ℤ) (bp : 0 < b) (v : (b : ℂ) * φ V = (N : ℂ)) :
    ∑ i ∈ R, a i * a i = N / b - 1 := by
  rw [character_average,sum_ordinary h _ (by rw [unit_class,map_one,map_one,one_mul])
    (by rw [z,zero_mul])] at v
  simp only [← w,map_intCast] at v
  have e : b * ((∑ i ∈ R, a i * a i) + 1) = N := by
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℂ))
    rw [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_sum]
    simp only [Int.cast_mul]
    exact v
  rw [← e,Int.mul_ediv_cancel_left _ bp.ne',add_sub_cancel_right]

omit [Fintype (SimpleClass (Center C))] in
include h in
theorem cross (φ ψ : K →+* ℂ) (ne : φ ≠ ψ) (a b : I → ℤ)
    (f : ∀ i, i ≠ ρ → (a i : ℂ) = φ (of i.rep))
    (g : ∀ i, i ≠ ρ → (b i : ℂ) = ψ (of i.rep))
    (z : ψ (of ρ.rep) = 0) : ∑ i ∈ R, a i * b i = -1 := by
  have q := Codegree.cross_character φ ψ
  rw [ite_eq_right ne,sum_ordinary h _ (by rw [unit_class,map_one,map_one,map_one,one_mul])
    (by rw [z,map_zero,mul_zero])] at q
  have e : ((∑ i ∈ R, a i * b i : ℤ) : ℂ) = -1 := by
    rw [Int.cast_sum,← eq_neg_iff_add_eq_zero.mpr q]
    apply sum_congr rfl
    intro i hi
    have ni := (mem_erase.mp (mem_erase.mp hi).2).1
    rw [Int.cast_mul,← f i ni,← g i ni,map_intCast]
  exact_mod_cast e

variable (A : Sorted (ρ:=ρ))

include h in
theorem table (hs : p.IsSpherical) (bc : P.c ≤ P.b) (ne : P.b ≠ P.c) :
    (P.sizes,A.labels.map W.entry) ∈ tables := by
  have val (i) (hi : i ∈ A.labels) : i ∈ R := (A.perm.mem_iff.trans mem_toList).mp hi
  have w (f : Entry → ℤ) : weight f (A.labels.map W.entry) =
      ∑ i ∈ R, f (W.entry i) := by
    simpa only [weight,List.map_map,Function.comp_def] using A.weight_eq (fun i => f (W.entry i))
  have m := A.possibilities_mem h P hs bc
  refine List.mem_flatMap.mpr ⟨_,m,?_⟩
  change _ ∈ if P.b = P.c then [] else
    ((rows P.sizes (A.labels.map (n)) (N/P.b - 1) (N/P.c - 1)).filter orthogonal).map (P.sizes,·)
  rw [ite_eq_right ne]
  refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · have e := rows_complete P.sizes (A.labels.map W.entry) (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact W.valid h hs _ (val _ hj))
    rw [w,w,List.map_map] at e
    have uu : (∑ i ∈ R, (W.entry i).pp) = N / P.b - 1 :=
      norm h _ _ W.va P.killed.1 _ P.bp (P.values hs).1
    have v : (∑ i ∈ R, (W.entry i).qq) = N / P.c - 1 :=
      norm h _ _ W.vb P.killed.2 _ P.cp (P.values hs).2
    rw [uu,v] at e
    exact e
  · unfold orthogonal
    apply decide_eq_true
    rw [w,w,w]
    have distinct : P.χ ≠ P.ξ := by
      intro e
      have r := P.row
      rw [e] at r
      exact P.jk (r.constituent hs P.col)
    have d (i) (hi : i ≠ ρ) := (P.pair.agree i hi).1.symm
    have uu := cross h P.pair.φ P.χ (by intro e; have z := P.pair.first; rw [e,P.killed.1] at z; contradiction) (n) W.a d (fun i _ => W.va i) P.killed.1
    have v := cross h P.pair.φ P.ξ (by intro e; have z := P.pair.first; rw [e,P.killed.2] at z; contradiction) (n) W.b d (fun i _ => W.vb i) P.killed.2
    exact ⟨uu,v,cross h _ _ distinct W.a W.b (fun i _ => W.va i) (fun i _ => W.vb i) P.killed.2⟩

end Data
end Eight

end CatLib.IsNearIntegralAt
