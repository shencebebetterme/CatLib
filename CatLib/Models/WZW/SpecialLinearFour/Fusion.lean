/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:19:41 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Graph
public import CatLib.Models.WZW.SymplecticFour.Positive
public import CatLib.FusionCategory.Pointed.Rank

/-! # Fusion with the vector representation of W(sl₄,4) -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

/-- The WZW modular tensor category at type `A₃`, level four. -/
abbrev S := W typeA 4

/-- The simple classes in their Dynkin labels. -/
abbrev labels : Label ≃ SimpleClass S := (quantumModel typeA 4).labels

theorem labels_empty : labels empty = fusionUnitClass ℂ := quantumModel_labels_vacuum typeA 4

private theorem model_finrank (t : DynkinType) (k : ℕ) (a b c : Weight t k) :
    let e := (quantumModel t k).labels
    (Module.finrank ℂ ((e c).rep ⟶ (e a).rep ⊗ (e b).rep) : ℂ) = t.verlinde k a b c :=
  (t.categorical_verlinde k (RibbonCategory.ribbon (C := W t k))
    (quantumModel t k).labels (quantumModel_labels_vacuum t k) _
    (fun i j => congrFun (congrFun (quantumModel_normalizedS t k) i) j) a b c).symm

/-- The multiplicity in `V ⊗ X` is one for each allowed addition of
a box and zero otherwise. -/
theorem vector_fusion (a b : Label) :
    Module.finrank ℂ ((labels b).rep ⟶ (labels vector).rep ⊗ (labels a).rep) =
      if Adj a b then 1 else 0 := by
  unfold labels
  apply Nat.cast_injective (R := ℂ)
  refine Eq.trans (model_finrank typeA 4 vector a b) ?_
  refine (TypeA.vector_verlinde (n := 3) (k := 4) (by decide) (by decide) a b).trans ?_
  by_cases e : Adj a b
  · rw [ite_eq_left ((step_iff a b).mpr e),ite_eq_left e,Nat.cast_one]
  · rw [ite_eq_right (mt (step_iff a b).mp e),ite_eq_right e,Nat.cast_zero]

/-- FP dimension in the Dynkin coordinates of the quantum-group model. -/
def dim (a : Label) : ℝ := fusionFPDim ℂ (labels a).rep

theorem dim_pos (a : Label) : 0 < dim a := fusionFPDim_rep_pos ℂ _

theorem dim_empty : dim empty = 1 := by
  rw [dim, labels_empty, fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit]

theorem dim_vector (a : Label) : ∑ b ∈ neighbors a, dim b = dim vector * dim a := by
  let := Fintype.ofEquiv Label labels
  unfold dim
  rw [← fusionFPDim_tensor, fusionFPDim_sum_simples, ← Equiv.sum_comp labels]
  simp [neighbors, Finset.sum_filter, vector_fusion]


abbrev R := RibbonCategory.ribbon (C := S)
theorem S_positive : PositiveRibbon R := quantumModel_positive _ _

end CatLib.WZW.SpecialLinearFour
