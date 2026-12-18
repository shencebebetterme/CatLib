/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:21:20 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Dichotomy
public import CatLib.FusionCategory.Witt.IntegralBraided

/-! # Adjoint containment at relative index at most two -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "I" => SimpleClass C
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))
local notation "e" => fusionUnitClass (C := C) k
local notation "B" => fusionBasedRingData (C := C) k
local notation "P" => ClosedSimpleClasses.invertibles k C

open Finset DegreeTwo
variable [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}

/-- A subcategory occupying at least half the dimension of T contains
the adjoint subcategory of T. This argument only needs the two Perron
identities and closure under duality and products. -/
theorem adjoint_le_of_half (le : S ≤ T) (half : T.fpDim ≤ 2 * S.fpDim) :
    T.adjoint ≤ S := by
  apply (property_le_iff ..).mp
  rw [property_adjoint,show adjointSubcategory T.property =
    simpleSupport ((B).adjointSupport T.mem) from adjointSubcategory_support k T.mem]
  intro X hx i hi
  apply (simple_rep ..).mp
  apply S.isTensor.of_generated k _ (hx i hi)
  rintro j ⟨a,ha,hj⟩
  apply (simple_rep ..).mpr
  by_cases h : S.mem a
  · exact (support_closed S).mul h (S.dual a h) hj
  let A := univ.filter S.mem
  let R := univ.filter T.mem
  have sub : A ⊆ R := fun i hi => mem_filter.mpr ⟨mem_univ _,le (mem_filter.mp hi).2⟩
  let V := R \ A
  have cap : ∑ l ∈ V, d l ^ 2 ≤ ∑ l ∈ A, d l ^ 2 := by
    rw [T.fpDim_eq_sum,S.fpDim_eq_sum] at half
    have eq := sum_sdiff sub (f := fun l => d l ^ 2)
    change (∑ l ∈ R, d l ^ 2) ≤ 2 * ∑ l ∈ A, d l ^ 2 at half
    unfold V
    linarith
  let p (b l : I) := realFusionMatrix k a l b * d b * d l
  have nn (b l : I) : 0 ≤ p b l :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (fusionMatrix k a.rep l b))
      (fusionFPDim_rep_pos k b).le) (fusionFPDim_rep_pos k l).le
  have full (b : I) (hb : b ∈ A) : ∑ l ∈ V, p b l = d a * d b ^ 2 := by
    have ss : S.mem b := (mem_filter.mp hb).2
    have row : ∑ l ∈ V, p b l = ∑ l, p b l := by
      apply sum_subset (subset_univ _)
      intro l _ hl
      have z : realFusionMatrix k a l b = 0 := by
        by_contra ne
        have occ := (nz a b l).mp ne
        apply hl
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (support_closed T).mul ha (le ss) occ⟩,?_⟩
        intro m
        exact h ((support_closed S).mul (mem_filter.mp m).2 (S.dual b ss)
          (((B).occurs_right_dual a b l).mp occ))
      simp [p,z]
    rw [row]
    calc
      _ = (∑ l, realFusionMatrix k a l b * d l) * d b := by
        rw [sum_mul]; exact sum_congr rfl fun l _ => mul_right_comm ..
      _ = _ := by rw [fpDim_mul_simple,sq,mul_assoc]
  have col (l : I) : ∑ b, p b l = d a * d l ^ 2 := by
    have z : ∑ b, realFusionMatrix k a l b * d b = d a * d l :=
      congrFun (realFusionMatrix_mulVec_fpDim k a) l
    unfold p
    rw [← sum_mul,z,sq,mul_assoc]
  have bound : ∑ b, ∑ l ∈ V, p b l ≤ ∑ b ∈ A, ∑ l ∈ V, p b l := by
    rw [sum_comm,sum_congr (s₁ := A) rfl full]
    simp_rw [col]
    rw [← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left cap (fusionFPDim_rep_pos k a).le
  have zero : ∑ b ∈ Aᶜ, ∑ l ∈ V, p b l = 0 := by
    have z := A.sum_add_sum_compl (fun b => ∑ l ∈ V, p b l)
    have pos := sum_nonneg (s := Aᶜ) (fun b _ => sum_nonneg (s := V) fun l _ => nn b l)
    linarith
  have out : (B).dual a ∈ Aᶜ := by
    refine mem_compl.mpr fun m => h ?_
    rw [← (B).dual_involutive a]
    exact S.dual _ (mem_filter.mp m).2
  have z := (sum_eq_zero_iff_of_nonneg (fun b _ => sum_nonneg (fun l _ => nn b l))).mp zero _ out
  by_contra ne
  have mem : j ∈ V := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    (support_closed T).mul ha (T.dual a ha) hj⟩,fun m => ne (mem_filter.mp m).2⟩
  have entry := (sum_eq_zero_iff_of_nonneg (fun l _ => nn _ l)).mp z j mem
  exact mul_ne_zero (mul_ne_zero ((nz _ _ _).mpr hj) (fusionFPDim_rep_pos k _).ne')
    (fusionFPDim_rep_pos k _).ne' entry

/-- A symmetric subcategory of dimension at least √(dim C / 2)
suffices in the integral nondegenerate case. -/
theorem groupTheoretical_of_large_symmetric [CharZero k] (nd : IsMugerNondegenerate C)
    (int : IsIntegralFusion (C := C) k) (sym : S ≤ S.centralizer)
    (size : fusionGlobalFPDim (C := C) k ≤ 2 * S.fpDim ^ 2) :
    IsGroupTheoreticalFusion k C := by
  apply groupTheoretical_of_adjoint_centralizer_le S sym _ int
  apply adjoint_le_of_half sym
  apply le_of_mul_le_mul_left _ S.fpDim_pos
  rw [S.fpDim_mul_centralizer_of_ambient_nondegenerate nd]
  exact size.trans_eq (by ring)

end CatLib.ClosedSimpleClasses
