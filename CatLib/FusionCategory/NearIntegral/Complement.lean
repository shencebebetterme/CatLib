/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:19:26 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Basic
public import CatLib.FusionCategory.EssentialImage
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # Recognizing a corank-one fusion subcategory by dimension -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass D)]

theorem ClosedSimpleClasses.complement_singleton (S : ClosedSimpleClasses k C)
    (x : SimpleClass C) (outside : ¬S.mem x)
    (dim : fusionGlobalFPDim (C:=C) k = S.fpDim + fusionFPDim k x.rep ^ 2) :
    ∀ i, S.mem i ↔ i ≠ x := by
  have le : univ.filter S.mem ⊆ univ.erase x := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => outside (e ▸ (mem_filter.mp hi).2),mem_univ _⟩
  rw [S.fpDim_eq_sum,fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))] at dim
  simp only [Equiv.refl_apply] at dim
  rw [← sum_erase_add _ _ (mem_univ x)] at dim
  intro i
  refine ⟨fun h e => outside (e ▸ h),fun ne => ?_⟩
  by_contra miss
  have lt : ∑ j ∈ univ.filter S.mem, fusionFPDim k j.rep^2 <
      ∑ j ∈ univ.erase x, fusionFPDim k j.rep^2 :=
    sum_lt_sum_of_subset le (i:=i) (mem_erase.mpr ⟨ne,mem_univ _⟩)
      (by simpa using miss) (sq_pos_of_pos (fusionFPDim_rep_pos k _))
      (fun _ _ _ => sq_nonneg _)
  exact lt.ne (add_right_cancel dim).symm

namespace FusionImage
variable (F : D ⥤ C) [F.Additive] [F.Linear k] [F.Monoidal]
    (ff : F.FullyFaithful) (pt : IsPointedTensorCategory (C:=D))
include pt

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] in
theorem image_invertible (i : SimpleClass C) (h : (classes k F ff).mem i) :
    IsTensorInvertible i.rep := by
  obtain ⟨Y,⟨e⟩⟩ := h
  let _ : Simple (F.obj Y) := Simple.of_iso e
  let l := LinearEquiv.ofBijective (F.mapLinearMap k (X:=Y) (Y:=Y)) (ff.map_bijective Y Y)
  have s := (IsMultifusionCategory.semisimple (k:=k) Y).simple_of_end_finrank_one k
    (l.finrank_eq.trans (finrank_endomorphism_simple_eq_one k (F.obj Y)))
  exact ((pt Y s).map F).of_iso e

include ff in
theorem nearGroup (x : SimpleClass C) (n : fusionFPDim k x.rep ≠ 1)
    (dim : fusionGlobalFPDim (C:=C) k = fusionGlobalFPDim (C:=D) k + fusionFPDim k x.rep^2) :
    IsNearIntegralAt k x ∧ (∀ i : SimpleClass C, IsTensorInvertible (SimpleClass.rep i) ↔ i ≠ x) ∧
      (∀ i, F.essImage (SimpleClass.rep i) ↔ i ≠ x) := by
  have out : ¬ IsTensorInvertible x.rep := fun h => n (fusionFPDim_rep_of_invertible k x h)
  have e := (classes k F ff).complement_singleton x
    (fun h => out (image_invertible F ff pt x h)) (by rw [fpDim,dim])
  exact ⟨⟨_,e⟩,fun i => ⟨fun h g => out (g ▸ h),fun h =>
    image_invertible F ff pt i ((e i).mpr h)⟩,e⟩

end FusionImage
end CatLib
