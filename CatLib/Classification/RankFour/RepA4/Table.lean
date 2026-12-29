/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:16:34 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
import CatLib.Classification.RankFour.Braiding.Integral

/-! # Dimension recognition for the representation rule of A₄

An integral fusion category of dimension twelve with a simple of dimension
three has three remaining simple objects, all invertible. The integral
table criterion identifies the fusion rule and forces that object into
slot one.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "T" => RankFour.Model.repA4.table

open Finset

def dimensions (i : Fin 4) : ℕ := if i = 1 then 3 else 1

theorem dimension_character : (T).DimensionCharacter (fun i => dimensions i) := by
  constructor
  · intro i
    unfold dimensions
    split <;> norm_num
  · intro i j
    exact_mod_cast (show ∀ a b : Fin 4, dimensions a * dimensions b =
      ∑ c, T a b c * dimensions c by decide +kernel) i j

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  {e : Fin 4 ≃ SimpleClass C}

theorem fpDim (h : categoryTable ℂ e = T) (i : Fin 4) :
    fusionFPDim ℂ (e i).rep = dimensions i := by
  rw [← categoryTable_fpDim ℂ e,h,dimension_character.fpDim_eq]

theorem total (h : categoryTable ℂ e = T) : fusionGlobalFPDim (C := C) ℂ = 12 := by
  rw [fusionGlobalFPDim_numbering ℂ e]
  norm_num [fpDim h,Fin.sum_univ_four,dimensions]

theorem integral (h : categoryTable ℂ e = T) : IsIntegralFusion (C := C) ℂ := by
  let := SimpleClass.fintype ℂ C
  intro X
  apply (integralClasses_iff ℂ X).mp
  intro i _
  obtain ⟨j,rfl⟩ := e.surjective i
  exact ⟨dimensions j,by rw [fpDim h,Int.cast_natCast]⟩

/-- The integral dimension data force the full table, with the chosen
three-dimensional class in the exceptional slot. -/
theorem exists_labels (mass : fusionGlobalFPDim (C := C) ℂ = 12)
    (int : IsIntegralFusion (C := C) ℂ) (x : SimpleClass C) (dim : fusionFPDim ℂ x.rep = 3) :
    ∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = T ∧ e 1 = x := by
  classical
  let := SimpleClass.fintype ℂ C
  let S := univ.erase x
  have sum : ∑ i ∈ S, fusionFPDim ℂ i.rep ^ 2 = 3 := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))] at mass
    simp only [Equiv.refl_apply] at mass
    rw [← sum_erase_add _ _ (mem_univ x),dim] at mass
    dsimp [S]
    linarith
  have rest (i : SimpleClass C) (hi : i ≠ x) : fusionFPDim ℂ i.rep = 1 := by
    have bound := single_le_sum (f := fun j => fusionFPDim ℂ j.rep ^ 2)
      (fun j _ => sq_nonneg _) (show i ∈ S from mem_erase.mpr ⟨hi,mem_univ _⟩)
    have pos := fusionFPDim_rep_pos ℂ i
    obtain ⟨z,hz⟩ := int i.rep
    rw [sum,hz] at bound
    rw [hz] at pos ⊢
    have p : 0 < z := by exact_mod_cast pos
    have q : z ^ 2 ≤ 3 := by exact_mod_cast bound
    have : z = 1 := by nlinarith
    rw [this,Int.cast_one]
  have rank : Fintype.card (SimpleClass C) = 4 := by
    have l : ∑ i ∈ S, fusionFPDim ℂ i.rep ^ 2 = (S.card : ℝ) := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => by
        rw [rest i (mem_erase.mp hi).1,one_pow])]
      simp
    have card : S.card = 3 := by exact_mod_cast l.symm.trans sum
    simp [S] at card
    omega
  obtain ⟨e,h⟩ := table_of_integral_twelve (Nat.card_eq_fintype_card.trans rank) int mass
  obtain ⟨a,rfl⟩ := e.surjective x
  refine ⟨e,h,congrArg e ?_⟩
  by_contra ne
  rw [fpDim h] at dim
  norm_num [dimensions,Ne.symm ne] at dim

end CatLib.RankFour.RepA4
