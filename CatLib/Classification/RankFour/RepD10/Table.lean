/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:39:43 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grading.PrimePower
public import CatLib.TensorCategory.Ribbon.UniquePivot
public import CatLib.FusionCategory.Finiteness.Pivotal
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
    d.degree i = 1 := by
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,hb⟩ := (show ∀ j : Fin 4, ∃ l, T j l l ≠ 0 by decide +kernel) a
  have n : 0 < categoryTable k e a b b := by rw [h]; exact Nat.pos_of_ne_zero hb
  have eq := d.mul_degree (e a) (e b) (e b) ((fusion_coeff_ne_zero_iff k _ _ _).mpr
    (Module.finrank_pos_iff_exists_ne_zero.mp n))
  exact mul_right_cancel (eq.symm.trans (one_mul _).symm)

theorem universal_trivial : Subsingleton (fusionUniversalGradingGroup k C) := by
  let d := fusionUniversalGrading k C
  have z (g : fusionUniversalGradingGroup k C) : g = 1 := by
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C g
    exact degree_one h d i
  exact ⟨fun a b => (z a).trans (z b).symm⟩

theorem perfect : adjointSubcategory (⊤ : ObjectProperty C) = ⊤ := by
  rw [← fusionUniversalGrading_neutral k C]
  exact eq_top_iff.mpr fun _ _ i _ => degree_one h (fusionUniversalGrading k C) i

omit [Fintype (SimpleClass C)] in
theorem unique_pivot : Subsingleton (PivotalStructure C) := by
  let := SimpleClass.fintype k C
  let := universal_trivial h
  have one := FusionGrading.identityAut_eq_one_of_subsingleton k C
  exact ⟨fun p q => p.parameterize.symm.injective ((one _).trans (one _).symm)⟩

variable [BraidedCategory C]

omit [Fintype (SimpleClass C)] in
theorem subsingleton_ribbon : Subsingleton (RibbonStructure C) := by
  let := unique_pivot h
  exact RibbonStructure.subsingleton_of_unique_pivot C

end Tensor
end CatLib.RankFour.RepD10
