/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.NonSelfDualClassification
public import CatLib.Classification.RankFour.ExceptionalPivotalCategory
public import CatLib.Classification.RankFour.Sphericality
public import CatLib.Models.RankFour.Invariants
public import CatLib.Models.RankFour.Dimensions

/-! # The dimension and coefficient bounds preceding the rank-four census

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, Theorem 5.1 (v2).
-/
@[expose] public section
namespace CatLib.RankFour
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- Theorem 5.1 of v2. The self-dual case uses the categorical dimension
bound before the pivotal search. The six dual-pair tables already have
explicit spectral bounds. -/
theorem rank_four_uniform_bounds {C : Type*} [Category* C] [FusionCategory ℂ C]
    (rank : Nat.card (SimpleClass C) = 4) :
    fusionGlobalFPDim (C:=C) ℂ < 3600 ∧
      ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 59 := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  have card : Fintype.card (SimpleClass C) = 4 := by rwa [← Nat.card_eq_fintype_card]
  have cut : fusionGlobalFPDim (C := C) ℂ < 3600 := by
    by_cases sd : SelfDualSimples C
    · obtain ⟨p,hs⟩ := spherical_of_rank_four rank
      exact selfDual_globalFPDim_lt_3600 sd card p hs
    obtain ⟨m,_,rep,_⟩ := classification_of_nonselfdual card sd
    rw [rep.globalFPDim_eq]
    linarith only [m.spectral_dimension_bound.1,
      show Real.sqrt 3 < 2 by norm_num [Real.sqrt_lt' (by norm_num : (0:ℝ)<2)]]
  refine ⟨cut,fun X Y Z => ?_⟩
  let e := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨i,rfl⟩ := e.surjective X
  obtain ⟨j,rfl⟩ := e.surjective Y
  obtain ⟨k,rfl⟩ := e.surjective Z
  exact (categoryTable_laws ℂ e).coefficient_le_of_globalFPDim_lt 59
    ((categoryTable_globalFPDim ℂ e).trans_lt (cut.trans_le (by norm_num))) i j k

end CatLib.RankFour
