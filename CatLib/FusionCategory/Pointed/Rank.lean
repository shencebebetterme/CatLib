/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:06:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Basic
public import CatLib.FusionCategory.Dimension.Epimorphism
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # When rank attains the global FP dimension

For a simple X, the epimorphism Xᘁ ⊗ X → 𝟙 gives FPdim(X)² ≥ 1.
Equality forces both arrows of the duality to be isomorphisms. Hence
rank(C) = FPdim(C) characterizes pointed fusion categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Invertible simple representatives have FP dimension one since d(Xᘁ) = d(X)
and d(Xᘁ ⊗ X) = 1. -/
theorem fusionFPDim_rep_of_invertible (i : SimpleClass C)
    (inv : IsTensorInvertible i.rep) : fusionFPDim k i.rep = 1 := by
  have := (inv.pairing_isIso (i.repᘁ : C)).1
  have e := (fusionFPDim_iso k (asIso (ε_ i.rep (i.repᘁ : C)))).trans (fusionFPDim_unit k)
  rw [fusionFPDim_tensor, fusionFPDim_dual_rep] at e
  nlinarith [fusionFPDim_rep_pos k i]

/-- Every simple contributes at least one to the global FP dimension. -/
theorem one_le_fusionFPDim_sq (i : SimpleClass C) : 1 ≤ fusionFPDim k i.rep ^ 2 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let f := ε_ i.rep (i.repᘁ : C)
  let : Epi f := (coevaluation_mono_evaluation_epi _ _ (id_nonzero i.rep)).2
  have e := fusionFPDim_kernel_add_of_epi k f
  rw [fusionFPDim_tensor,fusionFPDim_dual_rep,fusionFPDim_unit,← sq] at e
  rw [e,le_add_iff_nonneg_left]
  by_cases z : IsZero (kernel f)
  · exact (fusionFPDim_of_isZero k z).ge
  · exact (fusionFPDim_pos_of_nonzero k _ z).le

/-- If FPdim(X)² = 1 for a simple X, evaluation and coevaluation
exhibit its right dual as a two-sided tensor inverse. -/
theorem tensorInvertible_of_fusionFPDim_sq (i : SimpleClass C) (e : fusionFPDim k i.rep ^ 2 = 1) :
    IsTensorInvertible i.rep := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  obtain ⟨mono,epi⟩ := coevaluation_mono_evaluation_epi i.rep (i.repᘁ : C) (id_nonzero i.rep)
  let : IsIso (ε_ i.rep (i.repᘁ : C)) := isIso_of_epi_of_fusionFPDim k _ (by
    rw [fusionFPDim_tensor,fusionFPDim_dual_rep,fusionFPDim_unit,← sq,e])
  let f := η_ i.rep (i.repᘁ : C)
  let := FusionCategory.projective k (𝟙_ C)
  let := injective_of_projective (𝟙_ C)
  let : IsSplitMono f := IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) f,Injective.comp_factorThru _ _⟩
  let := isIso_of_epi_of_fusionFPDim k (retraction f) (by
    rw [fusionFPDim_tensor,fusionFPDim_dual_rep,fusionFPDim_unit,← sq,e])
  let : IsIso f := IsIso.of_mono_retraction f
  exact isTensorInvertible_of_pairing i.rep (i.repᘁ : C)

variable [Fintype (SimpleClass C)]

/-- Rank is a lower bound on FPdim(C). -/
theorem rank_le_globalFPDim : (Fintype.card (SimpleClass C) : ℝ) ≤ fusionGlobalFPDim (C := C) k := by
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : SimpleClass C) _ =>
    one_le_fusionFPDim_sq k i)

/-- Equality in the rank bound holds exactly for pointed categories. -/
theorem pointed_iff_globalFPDim_eq_rank :
    IsPointedTensorCategory (C := C) ↔
      fusionGlobalFPDim (C := C) k = (Fintype.card (SimpleClass C) : ℝ) := by
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  constructor
  · intro pointed
    have dim (i : SimpleClass C) := fusionFPDim_rep_of_invertible k i (pointed _ inferInstance)
    simp [dim]
  · intro eq X simple
    have dim (i : SimpleClass C) : fusionFPDim k i.rep ^ 2 = 1 := by
      by_contra ne
      have lt := Finset.sum_lt_sum (s := Finset.univ)
        (fun (j : SimpleClass C) _ => one_le_fusionFPDim_sq k j)
        ⟨i,Finset.mem_univ i,lt_of_le_of_ne (one_le_fusionFPDim_sq k i) (Ne.symm ne)⟩
      exact (ne_of_lt lt) (by simpa using eq.symm)
    let i := SimpleClass.of X
    let e : i.rep ≅ X := SimpleClass.repOfIso X
    obtain ⟨Y,⟨s⟩,⟨t⟩⟩ := tensorInvertible_of_fusionFPDim_sq k i (dim i)
    exact ⟨Y,⟨whiskerRightIso e.symm Y ≪≫ s⟩,⟨whiskerLeftIso Y e.symm ≪≫ t⟩⟩

end CatLib
