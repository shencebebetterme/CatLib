/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:36:10 +08:00
-/
module

public import CatLib.Models.Haagerup.Algebra
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Dimension.FreeGram

/-! # The free bimodule Gram matrix for the Haagerup algebra -/

@[expose] public section
noncomputable section
namespace CatLib.Haagerup
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

abbrev line (i : Label) : Category := (labels i).rep

def dimension (i : Label) : ℝ := if i.val < 3 then 1 else (3+Real.sqrt 13)/2

def mult (i j k : Label) : ℕ := if allows i j k then 1 else 0

theorem character : (categoryTable ℂ labels).DimensionCharacter dimension := by
  constructor
  · intro i
    unfold dimension; split <;> positivity
  · intro i j
    simp_rw [table]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_succ,allows,dimension] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

theorem fp (i : Label) : fusionFPDim ℂ (line i) = dimension i :=
  (categoryTable_fpDim ℂ labels i).symm.trans (character.fpDim_eq i)

theorem line_pair (i j k : Label) :
    Module.finrank ℂ (line i ⟶ line j ⊗ line k) = mult j k i := table j k i

def line_iso (i : Label) : line i ≅ GradedVec.line ℂ i :=
  let := GradedVec.simple_line ℂ i
  SimpleClass.repOfIso (GradedVec.line ℂ i)

def weight (i : Label) : ℕ := (if i = 0 then 1 else 0) + (if i = 3 then 1 else 0)

theorem component (i : Label) :
    Module.finrank ℂ (line i ⟶ algebra.X) = weight i := by
  let e : algebra.X ≅ line 0 ⊞ line 3 := biprod.mapIso (line_iso 0).symm (line_iso 3).symm
  let b : (line i ⟶ line 0 ⊞ line 3) ≃ₗ[ℂ] (line i ⟶ line 0) × (line i ⟶ line 3) :=
    { toFun := fun f => (f ≫ biprod.fst, f ≫ biprod.snd)
      invFun := fun p => biprod.lift p.1 p.2
      left_inv := by intro f; ext <;> simp
      right_inv := by intro f; simp
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  rw [((Linear.homCongr ℂ (Iso.refl _) e).trans b).finrank_eq,Module.finrank_prod]
  simp [line,simpleClass_hom_finrank,weight]

theorem algebra_dimension : fusionFPDim ℂ algebra.X = 1 + (3+Real.sqrt 13)/2 := by
  let := SimpleClass.fintype ℂ Category
  rw [fusionFPDim_sum_simples,← Equiv.sum_comp labels]
  change ∑ i, (Module.finrank ℂ (line i ⟶ algebra.X) : ℝ) * fusionFPDim ℂ (line i) = _
  simp_rw [component,fp]
  norm_num [weight,dimension,Fin.sum_univ_succ]

private theorem convolution (H : Category ⥤ Category) [H.Additive] (i : Label) (Y : Category) :
    Module.finrank ℂ (line i ⟶ H.obj Y) = ∑ j, Module.finrank ℂ (line j ⟶ Y) *
      Module.finrank ℂ (line i ⟶ H.obj (line j)) := by
  let := SimpleClass.fintype ℂ Category
  rw [hom_finrank_map_eq_sum_simples ℂ H,← Equiv.sum_comp labels]

def gram (i j : Label) : ℕ :=
  ∑ t : Label, (∑ x, weight x * mult j x t) * (∑ x, weight x * mult x t i)

theorem free_pair (i j : Label) :
    Module.finrank ℂ (line i ⟶ algebra.X ⊗ (line j ⊗ algebra.X)) = gram i j := by
  refine (convolution (tensorLeft algebra.X) i (line j ⊗ algebra.X)).trans ?_
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  · refine (convolution (tensorLeft (line j)) t algebra.X).trans ?_
    exact Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) (component x) (line_pair t j x)
  · refine (convolution (tensorRight (line t)) i algebra.X).trans ?_
    exact Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) (component x) (line_pair i x t)

end CatLib.Haagerup
