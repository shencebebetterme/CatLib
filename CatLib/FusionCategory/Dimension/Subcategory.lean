/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:23:50 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionCategory.SubcategoryLattice

/-! # Frobenius–Perron dimension of a fusion subcategory

Its intrinsic dimension is the sum of squared ambient dimensions of its
simple objects. It is strictly increasing under proper inclusion.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace CatLib.ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

/-- The global dimension computed in the inherited fusion category. -/
def fpDim (S : Sub) : ℝ :=
  letI := S.fusionCategory
  fusionGlobalFPDim (C := S.Category) k

/-- A fusion subcategory has the inherited FP dimensions on every object. -/
theorem fpDim_obj (S : Sub) (X : S.Category) :
    letI := S.fusionCategory
    fusionFPDim k X = fusionFPDim k X.obj := by
  let := S.fusionCategory
  let F := S.property.ι
  exact (fusionFPDim_map k F (fun A B => (Functor.Monoidal.μIso F A B).symm) (Functor.Monoidal.εIso F).symm X).symm

/-- The intrinsic global FP dimension expressed in the ambient simple classes. -/
theorem fpDim_eq_sum (S : Sub) :
    S.fpDim = ∑ i ∈ Finset.univ.filter S.mem, fusionFPDim k i.rep ^ 2 := by
  let := S.fusionCategory
  let e := S.simpleEquiv.symm
  rw [fpDim, fusionGlobalFPDim_numbering k e, Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter S.mem ↔ S.mem i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [S.fpDim_obj]
  have eq := S.underlyingRepIso (e i)
  have hi : S.simpleEquiv (e i) = i := S.simpleEquiv.apply_symm_apply i
  rw [hi] at eq
  rw [fusionFPDim_iso k eq.symm]

/-- The full subcategory on every simple label has dimension `FPdim(C)`. -/
theorem fpDim_top : (⊤ : Sub).fpDim = fusionGlobalFPDim (C := C) k := by
  classical
  rw [fpDim_eq_sum, fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  simp [show (⊤ : Sub).mem = fun _ => True from rfl]

/-- A strict inclusion of fusion subcategories strictly increases global FP dimension. -/
theorem strictMono_fpDim : StrictMono (fpDim (k := k) (C := C)) := by
  intro S T lt
  rw [fpDim_eq_sum, fpDim_eq_sum]
  have incl : Finset.univ.filter S.mem ⊆ Finset.univ.filter T.mem := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt.le (Finset.mem_filter.mp hi).2⟩
  obtain ⟨j, hj, miss⟩ : ∃ j, T.mem j ∧ ¬S.mem j := by
    by_contra! h
    exact lt.not_ge (fun {i} hi => h i hi)
  apply Finset.sum_lt_sum_of_subset incl (i := j) (by simpa using hj) (by simpa using miss)
  · exact sq_pos_of_pos (fusionFPDim_rep_pos k j)
  · exact fun _ _ _ => sq_nonneg _

end CatLib.ClosedSimpleClasses
