/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:00:51 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Catalog
public import CatLib.Classification.RankFive.PrimeUnits
public import CatLib.Models.RankFive.Verification
public import CatLib.FusionCategory.Center.NumberedInductionGram
public import CatLib.FusionCategory.Grading.CentralPointed
public import CatLib.FusionCategory.NearIntegral.Table

/-! # Maximal near groups of dimension twenty

The Klein and cyclic rules have the same dimension data and the same
induction overlaps. Their central lifts and quotients can therefore be
studied together, before identifying which action can occur.

This gives a direct argument for the maximal-group exclusion used in
S. Palcoux, hexagon 2611.00986v3, §8, p. 16.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.NearGroupTwenty
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

local notation "K" => Integral.Residual.klein20.record.rule
local notation "A" => RankFive.table Model.repAffine20

/-- Both order-four near groups with exceptional coefficient three. -/
def IsRule (t : FusionTable 5) : Prop := t = K ∨ t = A

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : IsRule (categoryTable ℂ e))

local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "X" => e 4
local notation "P" => invertibles ℂ C
local notation "L" => SimpleClass (Center C)
local notation "Z" => invertibles ℂ (Center C)

theorem klein_laws : (K).Laws 0 id := by decide +kernel

include h

theorem unit : e 0 = u := by
  rcases h with q|q
  · exact (klein_laws.simple_labels ℂ e q).1
  exact ((table_laws .repAffine20).simple_labels ℂ e q).1

theorem near : IsNearIntegralAt ℂ (X) := by
  rcases h with q|q
  · exact klein_laws.nearIntegralAt e q 4 (by decide) (by decide +kernel)
  exact (table_laws .repAffine20).nearIntegralAt e q 4 (by decide) (by decide +kernel)

theorem kappa : fusionMultiplicity ℂ (X).rep (X).rep (X).rep = 3 := by
  change categoryTable ℂ e 4 4 4 = 3
  rcases h with q|q <;> rw [q] <;> decide +kernel

theorem ordinary (i : Fin 5) (ne : i ≠ 4) : categoryTable ℂ e i 4 4 = 1 := by
  have all : ∀ j, j ≠ 4 → categoryTable ℂ e j 4 4 = 1 := by
    rcases h with q|q <;> rw [q] <;> decide +kernel
  exact all i ne

theorem diagonal : (categoryTable ℂ e).DiagonalSupport := by
  intro i
  refine ⟨4,?_⟩
  by_cases ne : i = 4
  · subst i
    rw [show categoryTable ℂ e 4 4 4 = 3 from kappa h]; decide
  rw [ordinary h i ne]
  decide

theorem dimension_one (i : I) (ne : i ≠ X) : fusionFPDim ℂ i.rep = 1 := by
  let := Fintype.ofEquiv (Fin 5) e
  rw [(near h).fusion_natural ne]
  obtain ⟨j,rfl⟩ := e.surjective i
  change (categoryTable ℂ e j 4 4 : ℝ) = 1
  rw [ordinary h j
    (fun t => ne (congrArg e t)),Nat.cast_one]

variable [Fintype (SimpleClass C)]

omit h in
theorem rank (e : Fin 5 ≃ I) : Fintype.card I = 5 := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

theorem ordinary_mass :
    ∑ i ∈ Finset.univ.erase (X), fusionFPDim ℂ i.rep ^ 2 = 4 :=
  four_mass (rank e) (dimension_one h)

theorem exceptional : fusionFPDim ℂ (X).rep = 4 := by
  have q := (near h).quadratic
  rw [kappa h,ordinary_mass h] at q
  push_cast at q
  nlinarith [fusionFPDim_rep_pos ℂ (X)]

theorem total : fusionGlobalFPDim (C := C) ℂ = 20 := by
  rw [fusionGlobalFPDim_eq_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ (X)),
    ordinary_mass h,exceptional h]
  norm_num

theorem line_iff (i : I) : IsTensorInvertible i.rep ↔ i ≠ X := by
  constructor
  · rintro hi rfl
    have a := fusionFPDim_rep_of_invertible ℂ (X) hi
    rw [exceptional h] at a
    norm_num at a
  · intro hi
    exact tensorInvertible_of_fusionFPDim_sq ℂ i (by rw [dimension_one h i hi,one_pow])

theorem unitOrder : Nat.card (Skeleton C)ˣ = 4 := by
  rw [← pointed_order, Fintype.card_subtype]
  have eq : Finset.univ.filter (P).mem = Finset.univ.erase (X) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
    exact line_iff h i
  rw [eq,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,rank e]

variable [Fintype (SimpleClass (Center C))]

theorem gram (i j : I) (hi : i ≠ X) :
    ∑ b : L, Restriction.coeff b i * Restriction.coeff b j =
      if j = X then 3 else if i = j then 5 else 1 := by
  obtain ⟨s,rfl⟩ := e.surjective i
  obtain ⟨t,rfl⟩ := e.surjective j
  apply (induction_gram_numbered e s t).trans
  simp only [e.injective.eq_iff]
  have formula : ∀ a b, a ≠ 4 →
      (∑ l, ∑ k, categoryTable ℂ e a l k * categoryTable ℂ e l b k) =
        if b = 4 then 3 else if a = b then 5 else 1 := by
    rcases h with q|q <;> rw [q] <;> decide +kernel
  exact formula s t (fun eq => hi (congrArg e eq))

end CatLib.RankFive.NearGroupTwenty
