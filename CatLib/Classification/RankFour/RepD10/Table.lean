/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:39:43 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grading.DiagonalSupport
public import CatLib.TensorCategory.Ribbon.UniquePivot
import CatLib.FusionRing.Table.PositiveCharacter

/-! # Dimensions and gradings of the dihedral fusion rule of order ten

Each simple occurs in a product which fixes one of its factors. Hence
every degree in a grading is trivial. In particular the adjoint category
is the entire category, and a braiding allows at most one ribbon structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

local notation "T" => RankFour.Model.repD10.table

def dimensions : Fin 4 → ℕ := ![1,1,2,2]

theorem dimension_character : (T).DimensionCharacter (fun i => dimensions i) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [dimensions]
  · intro i j
    exact_mod_cast (show ∀ a b : Fin 4, dimensions a * dimensions b =
      ∑ c, T a b c * dimensions c by decide +kernel) i j

theorem diagonalSupport : (T).DiagonalSupport := by
  unfold FusionTable.DiagonalSupport
  decide +kernel

section Tensor
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable k e = T)
include h

theorem fpDim (i : Fin 4) : fusionFPDim k (e i).rep = dimensions i := by
  rw [← categoryTable_fpDim k e,h,dimension_character.fpDim_eq]

theorem total : fusionGlobalFPDim (C := C) k = 10 := by
  rw [fusionGlobalFPDim_numbering k e]
  norm_num [fpDim h,Fin.sum_univ_four,dimensions]

theorem invertible_iff (i : SimpleClass C) :
    IsTensorInvertible i.rep ↔ i = e 0 ∨ i = e 1 := by
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [e.injective.eq_iff,e.injective.eq_iff]
  constructor
  · intro inv
    have dim := fusionFPDim_rep_of_invertible k _ inv
    rw [fpDim h] at dim
    exact (show ∀ i : Fin 4, dimensions i = 1 → i = 0 ∨ i = 1 by decide +kernel) j
      (by exact_mod_cast dim)
  · rintro (rfl|rfl) <;> apply tensorInvertible_of_fusionFPDim_sq k <;>
      norm_num [fpDim h,dimensions]

theorem not_pointed : ¬ IsPointedTensorCategory (C := C) := by
  intro pt
  have m := (invertible_iff h (e 2)).mp (pt _ inferInstance)
  simp at m

theorem nonunit_dimension (i : SimpleClass C) (ne : ¬ IsTensorInvertible i.rep) :
    fusionFPDim k i.rep = 2 := by
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [fpDim h]
  rw [invertible_iff h] at ne
  fin_cases j <;> simp [dimensions] at ne ⊢

/-- Each invertible fixes the first doublet. -/
theorem fixes (i : SimpleClass C) (hi : IsTensorInvertible i.rep) :
    Nonempty (i.rep ⊗ (e 2).rep ≅ (e 2).rep) := by
  have n : 0 < fusionMultiplicity k i.rep (e 2).rep (e 2).rep := by
    rcases (invertible_iff h i).mp hi with rfl|rfl
    · change 0 < categoryTable k e 0 2 2
      rw [h]; decide +kernel
    · change 0 < categoryTable k e 1 2 2
      rw [h]; decide +kernel
  obtain ⟨f,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp n
  let := hi.isEquivalence_tensorLeft
  let : Simple (i.rep ⊗ (e 2).rep) := simple_obj (tensorLeft i.rep) _
  let := isIso_of_hom_simple nz
  exact ⟨(asIso f).symm⟩

open scoped Classical
variable [Fintype (SimpleClass C)]

theorem degree_one {G : Type*} [Group G] (d : FusionGrading k C G) (i : SimpleClass C) :
    d.degree i = 1 := diagonalSupport.degree_one h d i

theorem universal_trivial : Subsingleton (fusionUniversalGradingGroup k C) :=
  diagonalSupport.universal_trivial h

theorem perfect : adjointSubcategory (⊤ : ObjectProperty C) = ⊤ :=
  diagonalSupport.perfect h

omit [Fintype (SimpleClass C)] in
theorem unique_pivot : Subsingleton (PivotalStructure C) :=
  diagonalSupport.unique_pivot h

variable [BraidedCategory C]

omit [Fintype (SimpleClass C)] in
theorem subsingleton_ribbon : Subsingleton (RibbonStructure C) := by
  let := unique_pivot h
  exact RibbonStructure.subsingleton_of_unique_pivot C

end Tensor
end CatLib.RankFour.RepD10
