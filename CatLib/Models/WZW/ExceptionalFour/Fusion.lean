/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:41:27 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGFusion
public import CatLib.Models.WZW.SymplecticFour.Charge

/-! # The seven-dimensional representation at level four -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

abbrev Label := Weight .G₂ 4
abbrev S := W .G₂ 4
abbrev labels : Label ≃ SimpleClass S := (quantumModel .G₂ 4).labels
abbrev empty : Label := Weight.vacuum .G₂ 4
def extra : Label := ⟨![0,3],by decide⟩
def vector : Label := TypeG.vector (k := 4) (by decide)
abbrev ambient := Witt.ofCategory ℂ S (quantumModel .G₂ 4).nondegenerate

theorem labels_empty : labels empty = fusionUnitClass ℂ := quantumModel_labels_vacuum .G₂ 4

def Adj (a b : Label) : Prop :=
  (∃ j : Bool × Fin 3, b.degree = a.degree + TypeG.step j) ∨ b = a ∧ a.val 1 ≠ 0
instance (a b : Label) : Decidable (Adj a b) := by unfold Adj; infer_instance
def neighbors (a : Label) := Finset.univ.filter (Adj a)

private theorem model_finrank (t : DynkinType) (k : ℕ) (a b c : Weight t k) :
    let e := (quantumModel t k).labels
    (Module.finrank ℂ ((e c).rep ⟶ (e a).rep ⊗ (e b).rep) : ℂ) = t.verlinde k a b c :=
  (t.categorical_verlinde k (RibbonCategory.ribbon (C := W t k))
    (quantumModel t k).labels (quantumModel_labels_vacuum t k) _
    (fun i j => congrFun (congrFun (quantumModel_normalizedS t k) i) j) a b c).symm


theorem vector_fusion (a b : Label) :
    Module.finrank ℂ ((labels b).rep ⟶ (labels vector).rep ⊗ (labels a).rep) =
      if Adj a b then 1 else 0 := by
  unfold labels
  apply Nat.cast_injective (R := ℂ)
  refine Eq.trans (model_finrank .G₂ 4 vector a b) ?_
  by_cases h : b = a
  · subst b
    refine (TypeG.vector_verlinde_self (k := 4) (by decide) a).trans ?_
    have t := (show ∀ i : Label, Adj i i ↔ i.val 1 ≠ 0 by decide +kernel) a
    split_ifs <;> simp_all
  refine (TypeG.vector_verlinde (k := 4) (by decide) a b h).trans ?_
  unfold Adj
  split_ifs <;> simp_all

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

end CatLib.WZW.ExceptionalFour
