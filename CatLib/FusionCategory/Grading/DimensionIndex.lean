/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:41:38 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DimensionFields
public import CatLib.FusionRing.Grading.GradedFPDimension

/-! # Index of the fusion subcategory over the global Perron field -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "D" => fusionGlobalFPDim (C := C) k
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) k:ℂ)⟯

/-- Gannon–Schopieray's grading either is trivial or cuts the total
dimension by an integer factor at least two on the neutral component. -/
theorem dimension_index :
    (∀ i : SimpleClass C, (fusionFPDim k i.rep : ℂ) ∈ K) ∨
      ∃ m : ℕ, 2 ≤ m ∧ D = m * (dimensionSubcategory (C := C) k K).fpDim := by
  let B := fusionBasedRingData (C := C) k
  have hu := (fusionBasedRingData_isFusion (C := C) k).2
  obtain ⟨δ,faith,neutral⟩ := B.exists_galois_dimension_grading hu
  have eq (i : SimpleClass C) : δ.degree i = 1 ↔ (fusionFPDim k i.rep:ℂ) ∈ K := by
    rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep,fusionGlobalFPDim_eq_basedRing]
    exact neutral i
  by_cases h : ∀ i, δ.degree i = 1
  · exact Or.inl fun i => (eq i).mp (h i)
  push Not at h
  obtain ⟨i,hi⟩ := h
  let : Nontrivial B.DimensionGal := ⟨δ.degree i,1,hi⟩
  let : Finite B.DimensionGal := Finite.of_surjective δ.degree faith
  let := Fintype.ofFinite B.DimensionGal
  refine Or.inr ⟨Fintype.card B.DimensionGal,Fintype.one_lt_card,?_⟩
  rw [ClosedSimpleClasses.fpDim_eq_sum,Finset.sum_filter]
  conv_lhs => rw [fusionGlobalFPDim_eq_basedRing]
  refine (B.globalFPDim_eq_card_mul_neutral δ hu faith).trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (if δ.degree j = 1 then B.fpDim (B.basis j)^2 else 0) =
    if (fusionFPDim k j.rep:ℂ) ∈ K then fusionFPDim k j.rep^2 else 0
  rw [eq,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  rfl

end CatLib
