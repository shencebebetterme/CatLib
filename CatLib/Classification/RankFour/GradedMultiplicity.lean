/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:47:23 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.GradedFibonacci
public import CatLib.Classification.RankFour.DimensionCutoff

/-! # Multiplicities of faithfully graded rank-four categories -/

@[expose] public section
namespace CatLib.RankFour
open CategoryTheory
open scoped Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The two possible dimensions in the non-weakly-integral faithfully graded
case are both strictly below two. Hence all fusion coefficients are zero or one. -/
theorem multiplicity_le_one_of_grading {G : Type*} [Group G] [Fintype G] [Nontrivial G]
    (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful) (rank : Fintype.card (SimpleClass C) = 4)
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) (i j k : SimpleClass C) :
    fusionMultiplicity ℂ i.rep j.rep k.rep ≤ 1 := by
  let e := (Fintype.equivFinOfCardEq rank).symm
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  obtain ⟨w,rfl⟩ := e.surjective k
  obtain ⟨φ,_,lt,two⟩ := (graded_fibonacci_dimensions γ hf rank nw).2
  have bound := (categoryTable_laws ℂ e).coefficient_le_fpDim u v w
  rw [categoryTable_fpDim, fusionFPDim_eq_basedRing, fusionObjectClass_rep] at bound
  change (_ : ℝ) ≤ (fusionBasedRingData (C := C) ℂ).fpDim ((fusionBasedRingData ℂ).basis (e u)) at bound
  have small : (categoryTable ℂ e u v w : ℝ) < 2 := by
    rcases two (e u) with one | fib
    · linarith only [bound,one]
    · linarith only [bound,fib,lt]
  change categoryTable ℂ e u v w ≤ 1
  exact Nat.le_of_lt_succ (by exact_mod_cast small)

end CatLib.RankFour
