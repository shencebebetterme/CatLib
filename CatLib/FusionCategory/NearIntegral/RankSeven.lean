/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:26:06 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.FourConstituents
public import CatLib.FusionCategory.NearIntegral.PointedCommutativity
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.FusionRing.Commutativity
public import Mathlib.GroupTheory.PGroup

/-! # Commutativity of irrational near-integral fusion in rank seven -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option maxHeartbeats 950000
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

local notation "U" => (Skeleton C)ˣ
local notation "T" => (univ.erase ρ)
local notation "P" => (fun i : I => IsTensorInvertible (SimpleClass.rep i))

include h
theorem noninvertible_count :
    ((T).card : ℤ) + 3 * ((T).filter (fun i => ¬ P i)).card ≤ N := by
  have e : ∑ i ∈ T, (1 + if ¬ P i then (3 : ℤ) else 0) ≤ N := by
    apply sum_le_sum
    intro i hi
    have f := h.fusion_natural (mem_erase.mp hi).1
    have z := fusionFPDim_rep_pos ℂ i
    rw [f] at z
    have pos : 0 < n i := by dsimp only; exact_mod_cast z
    split_ifs with no
    · nlinarith
    · have ne : n i ≠ 1 := by
        intro bad
        apply no
        apply tensorInvertible_of_fusionFPDim_sq ℂ
        have t : fusionFPDim ℂ i.rep = 1 := f.trans (by dsimp only at bad; exact_mod_cast bad)
        rw [t,one_pow]
      have : 2 ≤ n i := by omega
      nlinarith
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_comm _ (3 : ℤ)] at e
  exact e

theorem unit_count (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    Nat.card (U) = ((T).filter P).card := by
  have no : ¬ IsTensorInvertible ρ.rep := by
    intro inv
    apply irr
    refine ⟨N + 1,?_⟩
    rw [h.global_real,fusionFPDim_rep_of_invertible ℂ ρ inv,one_pow,Int.cast_add,Int.cast_one]
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let s := (T).filter P
  let f (i : s) := ((isTensorInvertible_iff_isUnit i.val.rep).mp
    (mem_filter.mp i.property).2).unit
  have eq : Function.Bijective f := by
    constructor
    · intro i j e
      have w : toSkeleton i.val.rep = toSkeleton j.val.rep := congrArg Units.val e
      apply Subtype.ext
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr
        (toSkeleton_eq_toSkeleton_iff.mp w)
    intro u
    let X := (fromSkeleton C).obj u.val
    have hx : toSkeleton X = u := toSkeleton_fromSkeleton_obj _
    have inv : IsTensorInvertible X := (isTensorInvertible_iff_isUnit X).mpr (hx ▸ u.isUnit)
    let := inv.simple
    have vi := inv.of_iso (SimpleClass.repOfIso X).symm
    have ne : SimpleClass.of X ≠ ρ := fun e => no (e ▸ vi)
    refine ⟨⟨.of X,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,vi⟩⟩,?_⟩
    exact Units.ext ((toSkeleton_eq_toSkeleton_iff.mpr ⟨SimpleClass.repOfIso X⟩).trans hx)
  rw [← Nat.card_congr (Equiv.ofBijective f eq),Nat.card_eq_fintype_card,Fintype.card_coe]

/-- No irrationality or restriction on the rank is needed for this criterion. -/
theorem commutative_of_two_noninvertibles (ab : IsMulCommutative (U))
    (small : ((T).filter (fun i => ¬ P i)).card ≤ 2) :
    IsMulCommutative (GrothendieckRing C) := by
  let E := grothendieckFusionEquiv (C := C) ℂ
  let B := fusionBasedRingData (C := C) ℂ
  have r : IsMulCommutative (fusionMatrixAlgebra (C := C) ℂ) := by
    apply B.commutative_of_two_exceptions (fusionBasedRingData_isFusion ℂ).2 _ small
    intro i hi j hj
    have e : of i.rep * of j.rep = of j.rep * of i.rep := by
      by_cases a : i = ρ
      · rw [a,h.exceptional_commutes]
      by_cases b : j = ρ
      · rw [b,h.exceptional_commutes]
      have vi : P i := Classical.byContradiction fun t => hi (mem_filter.mpr ⟨mem_erase.mpr ⟨a,mem_univ _⟩,t⟩)
      have vj : P j := Classical.byContradiction fun t => hj (mem_filter.mpr ⟨mem_erase.mpr ⟨b,mem_univ _⟩,t⟩)
      let g := ((isTensorInvertible_iff_isUnit i.rep).mp vi).unit
      let l := ((isTensorInvertible_iff_isUnit j.rep).mp vj).unit
      have t : toSkeleton (i.rep ⊗ j.rep) = toSkeleton (j.rep ⊗ i.rep) := by
        rw [Skeleton.toSkeleton_tensorObj,Skeleton.toSkeleton_tensorObj]
        exact congrArg Units.val (ab.is_comm.comm g l)
      rw [← of_tensor,← of_tensor]
      exact of_iso (toSkeleton_eq_toSkeleton_iff.mp t).some
    have t := congrArg E e
    simp only [E,map_mul,grothendieckFusionEquiv_of,fusionObjectClass_rep] at t
    exact t
  refine ⟨⟨fun x y => E.injective ?_⟩⟩
  rw [map_mul,map_mul,r.is_comm.comm]

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

/-- Dong–Schopieray, Proposition 4.4, through rank seven. -/
theorem commutative_of_rank_le_seven (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (small : Nat.card (I) ≤ 7) : IsMulCommutative (GrothendieckRing C) := by
  rcases small.eq_or_lt with rank | lower
  · by_cases pt : ∀ i : I, i ≠ ρ → P i
    · exact h.commutative_of_pointed_complement pt irr
    push Not at pt
    obtain ⟨i,hi,ni⟩ := pt
    have nonempty : 0 < ((T).filter (fun i => ¬ P i)).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,ni⟩⟩
    obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
    by_contra bad
    have q := bad
    rw [commutative_iff_multiplicity_free p] at q
    push Not at q
    obtain ⟨b,v⟩ := q
    rw [vacuum_induction] at v
    have dim := h.repetition_seven p hs irr rank b v
    have t : (T).card = 6 := by
      rw [card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card,rank]
    have count := h.noninvertible_count
    have total : Nat.card (U) + ((T).filter (fun i => ¬ P i)).card = 6 := by
      rw [h.unit_count irr,card_filter_add_card_filter_not,t]
    apply bad
    apply h.commutative_of_two_noninvertibles _ (by omega)
    rcases (show Nat.card (U) = 4 ∨ Nat.card (U) = 5 by omega) with four | five
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) four
    · let : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact (isCyclic_of_prime_card five).isMulCommutative
  exact h.commutative_of_rank_le_six irr (by omega)

end CatLib.IsNearIntegralAt
