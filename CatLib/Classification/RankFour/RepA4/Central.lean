/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:26:24 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Table
public import CatLib.Classification.RankFour.RepA4.Rotation
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.FusionCategory.NearIntegral.Signs
public import CatLib.TensorCategory.Deequivariantization.Prime

/-! # The transparent pointed subcategory of the A₄ rule

The exceptional square has multiplicity two. A nontransparent simple in
the complement would force that multiplicity to vanish. This identifies a
Tannakian subcategory of dimension three even when the entire braiding is
symmetric.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "T" => RankFour.Model.repA4.table

open ClosedSimpleClasses FusionCenter Finset
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 4 ≃ SimpleClass C}

theorem invertible_iff (h : categoryTable ℂ e = T) (i : SimpleClass C) :
    IsTensorInvertible i.rep ↔ i ≠ e 1 := by
  obtain ⟨j,rfl⟩ := e.surjective i
  constructor
  · rintro inv eq
    have dim := fusionFPDim_rep_of_invertible ℂ _ inv
    rw [eq,fpDim h] at dim
    norm_num [dimensions] at dim
  · intro ne
    apply tensorInvertible_of_fusionFPDim_sq ℂ
    rw [fpDim h]
    have nj : j ≠ 1 := fun u => ne (congrArg e u)
    simp [dimensions,nj]

theorem near (h : categoryTable ℂ e = T) : IsNearIntegralAt ℂ (e 1) :=
  ⟨invertibles ℂ C,invertible_iff h⟩

section
variable [Fintype (SimpleClass C)]

theorem pointed_mass (h : categoryTable ℂ e = T) : (invertibles ℂ C).fpDim = 3 := by
  have d := total h
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))] at d
  simp only [Equiv.refl_apply] at d
  have set_eq : univ.filter (invertibles ℂ C).mem = univ.erase (e 1) := by
    ext i
    simp only [mem_filter,mem_erase,mem_univ,true_and,and_true]
    exact invertible_iff h i
  rw [← sum_erase_add _ _ (mem_univ (e 1)),fpDim h] at d
  rw [show dimensions 1 = 3 by decide] at d
  norm_num only [Nat.cast_ofNat] at d
  rw [fpDim_eq_sum,set_eq]
  linarith

end

section Braided
variable {B : Type*} [Category* B] [BraidedFusionCategory ℂ B]
  {f : Fin 4 ≃ SimpleClass B} (h : categoryTable ℂ f = T)
include h

variable [Fintype (SimpleClass B)]

theorem transparent : invertibles ℂ B ≤ centralizerClasses ℂ (⊤ : ObjectProperty B) := by
  intro i hi
  by_contra nt
  have z : categoryTable ℂ f 1 1 1 = 0 :=
    (near h).kappa_eq_zero ((invertible_iff h i).mp hi) nt
  rw [h] at z
  contradiction

theorem pointed_tannakian : (invertibles ℂ B).Tannakian :=
  ((invertibles ℂ B).tannakian_iff ((near h).symmetric_complement _ (invertible_iff h))).mpr
    (((near h).complement_tannakian_iff _ (invertible_iff h)).mpr (transparent h))

theorem pointed_twist (r : RibbonStructure B) {i : SimpleClass B} (hi : i ≠ f 1) :
    twistScalar ℂ r i = 1 :=
  ((near h).transparent_iff_twist r hi).mp (transparent h ((invertible_iff h _).mpr hi))

end Braided
end CatLib.RankFour.RepA4
