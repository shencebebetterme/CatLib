/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:43:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeSurvivors
public import CatLib.FusionCategory.Frobenius.UnitStage
public import CatLib.FusionCategory.Frobenius.DimensionField

/-! # The unit actors as a base for relative splitting

A fusion subcategory preserving the surviving labels makes their
rational span stable under its whole dimension field. The unit
actors preserve both parts of the orbit by categorical reciprocity.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}

private theorem label_mem {U : Set I} (i : ↥(univ.filter (· ∈ U))) : i.val ∈ U :=
  (mem_filter.mp i.property).2

theorem stable_of_action {S : ClosedSimpleClasses ℂ C}
    (act : ∀ i ∈ piece C n x ∩ V, ∀ j ∈ orbit (B) S.mem i, j ∈ piece C n x ∩ V) :
    StableOn n x V (dimField {i | S.mem i}) := by
  intro t ht z hz
  have mem := (field_mem (closed_labels S)).mp ht
  induction hz using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    exact space_subset (fun j hj => act i.val (label_mem i) j hj)
      (translate S i.val mem)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a

theorem scalar_support (test : ScalarTest s V l b) (hy : y ∈ piece C n x)
    {z : I} (hz : z ∈ orbit (B) (unitStage n x).mem y) : z ∈ V ↔ y ∈ V := by
  have r := (inside hy hz).2
  rw [← not_iff_not,(test.support z),(test.support y)]
  constructor
  · intro m
    simpa only [div_mul_div_cancel₀ ((signed_weights C).nonzero z)] using r.2.mul m
  · intro m
    simpa only [div_mul_div_cancel₀ ((signed_weights C).nonzero y)] using r.1.mul m

theorem units_stable (test : ScalarTest s V l b) (n : ℕ) (x : I) :
    StableOn n x V (dimField (unitActors n x)) := by
  have eq : unitActors n x = {i | (unitStage n x).mem i} := Set.ext fun _ => unitStage_iff.symm
  rw [eq]
  apply stable_of_action (S := unitStage n x)
  rintro y ⟨hy,hit⟩ j hj
  exact ⟨(inside hy hj).1,(scalar_support test hy hj).mpr hit⟩

theorem missing_degree (test : ScalarTest s V l b) (out : x ∉ V) (n : ℕ) :
    degree (unitActors n x) ≤ degree (piece C n x \ V) := by
  apply compare ((signed_weights C).nonzero x)
  intro i hi
  rw [mul_comm]
  apply image_mem
  intro j occ
  have mem : j ∈ orbit (B) (unitStage n x).mem x :=
    ⟨i,unitStage_iff.mpr hi,occ⟩
  have hx : x ∈ piece C n x := (piece_eq_iff ..).mp rfl
  exact ⟨(inside hx mem).1,fun hit => out ((scalar_support test hx mem).mp hit)⟩

theorem units_le (n : ℕ) (x : I) : dimField (unitActors n x) ≤ K n :=
  field_le (fun _ hi => hi.1)

theorem units_alternative (test : ScalarTest s V l b)
    {P : Ideal (integralClosure ℤ ℂ)} (place : AtPlace s b l P) (n : ℕ) (x : I) :
    MovesOver (K n) (dimField (unitActors n x)) P ∨
      space (piece C n x ∩ V) = orbitSpan n x :=
  or_iff_not_imp_left.mpr (relative_span test place (units_le n x) (units_stable test n x))

private theorem disjoint_card (U W S : Set I) (dis : Disjoint U W) (sub : U ∪ W ⊆ S) :
    (univ.filter (· ∈ U)).card + (univ.filter (· ∈ W)).card ≤ (univ.filter (· ∈ S)).card := by
  have hd : Disjoint (univ.filter (· ∈ U)) (univ.filter (· ∈ W)) :=
    disjoint_left.mpr fun i hi hj => Set.disjoint_left.mp dis
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,sub ?_⟩
  exact (mem_union.mp hi).imp (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)

theorem large_of_same_span (test : ScalarTest s V l b) (out : x ∉ V)
    (span : space (piece C n x ∩ V) = orbitSpan n x) :
    finrank ℚ (orbitSpan n x) + degree (unitActors n x) ≤ (O n x).card := by
  let U := piece C n x ∩ V
  let W := piece C n x \ V
  rw [← span]
  refine (Nat.add_le_add (degree_le U) ((missing_degree test out n).trans (degree_le W))).trans ?_
  apply disjoint_card
  · exact Set.disjoint_left.mpr fun _ hi hj => hj.2 hi.2
  · exact Set.union_subset Set.inter_subset_left Set.sdiff_subset

theorem small_forces_split (test : ScalarTest s V l b)
    {P : Ideal (integralClosure ℤ ℂ)} (place : AtPlace s b l P) (out : x ∉ V)
    (small : (O n x).card < finrank ℚ (orbitSpan n x) + degree (unitActors n x)) :
    MovesOver (K n) (dimField (unitActors n x)) P :=
  (units_alternative test place n x).resolve_right
    (fun span => small.not_ge (large_of_same_span test out span))

end CatLib.Frobenius.Tower.OrbitDegree
