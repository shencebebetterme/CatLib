/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:22:07 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Extract
public import CatLib.Classification.RankFour.TwoDTwo.Balance
public import CatLib.Models.RankFour.Catalog
public import CatLib.CategoryTheory.Monoidal.GrothendieckBiproduct
public import CatLib.FusionCategory.Grothendieck.ObjectClasses
import Mathlib.Tactic.Abel

/-! # The two generators and their actual splittings in each realization -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category MonoidalCategory TensorRightComparison Transition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}

open Limits GrothendieckRing
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Numbering in the rank-four catalogue. -/
def idx : State → Fin 4
  | (false,false) => 0
  | (true,false) => 1
  | (true,true) => 2
  | (false,true) => 3

theorem idx_injective : Function.Injective idx := by
  intro i j
  exact (show ∀ i j, idx i = idx j → i = j by decide +kernel) i j

local notation "L" => Model.evenPart2D2.table_laws
local notation "T" => Model.evenPart2D2.table

variable {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
local notation "a" => SimpleClass.rep (e 1)
local notation "y" => SimpleClass.rep (e 3)
include h

theorem line_square : Nonempty (𝟙_ C ≅ a ⊗ a) := by
  apply (of_eq_iff_iso ℂ).mp
  rw [of_iso ((L).unitRepIso ℂ e h).symm,FusionTable.tensor_class ℂ e h,Fin.sum_univ_four]
  norm_num [Model.table,selfDualTable,Matrix.cons_val]

theorem mixed_simple : Nonempty (a ⊗ y ≅ (e 2).rep) := by
  apply (of_eq_iff_iso ℂ).mp
  rw [FusionTable.tensor_class ℂ e h,Fin.sum_univ_four]
  norm_num [Model.table,selfDualTable,Matrix.cons_val]

theorem pass_simple : Nonempty (a ⊗ y ≅ y ⊗ a) := by
  apply (of_eq_iff_iso ℂ).mp
  rw [FusionTable.tensor_class ℂ e h,FusionTable.tensor_class ℂ e h]
  rfl

def normalIso : ∀ i, carrier a y i ≅ (e (idx i)).rep
  | (false,false) => ((L).unitRepIso ℂ e h).symm
  | (true,false) => Iso.refl _
  | (true,true) => (mixed_simple h).some
  | (false,true) => Iso.refl _

theorem distinct : Splitting.Distinct a y where
  simple i := Simple.of_iso (normalIso h i)
  separate i j u := idx_injective (e.injective (SimpleClass.eq_of_iso
    ((normalIso h i).symm ≪≫ u ≪≫ normalIso h j)))

theorem square_sum : Nonempty ((⨁ fun z => carrier a y (out z)) ≅ y ⊗ y) := by
  apply (of_eq_iff_iso ℂ).mp
  rw [of_biproduct,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,out,carrier]
  rw [of_iso ((L).unitRepIso ℂ e h).symm,of_iso (mixed_simple h).some,
    FusionTable.tensor_class ℂ e h,Fin.sum_univ_four]
  norm_num [Model.table,selfDualTable,Matrix.cons_val]
  simp only [two_mul]
  abel

def raw : Splitting a y where
  line := (line_square h).some
  pass := (pass_simple h).some
  col z := {
    i := biproduct.ι (fun w => carrier a y (out w)) z ≫ (square_sum h).some.hom
    r := (square_sum h).some.inv ≫ biproduct.π (fun w => carrier a y (out w)) z
    retract := by simp }
  orthogonal s t n := by
    simp only [assoc,Iso.hom_inv_id_assoc,biproduct.ι_π_ne _ n]
  total := by
    simp only [assoc,← Preadditive.comp_sum]
    simp_rw [← assoc (biproduct.π _ _),← Preadditive.sum_comp,biproduct.total]
    simp

theorem exists_matrices :
    ∃ (S : Splitting a y) (M : Matrices), S.diagram.Realizes M := by
  obtain ⟨S,q⟩ := (raw h).normalize
  exact ⟨S,(distinct h).matrices S q⟩

end CatLib.RankFour.TwoDTwo
