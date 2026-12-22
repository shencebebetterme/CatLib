/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:34:31 +08:00
-/
module

public import CatLib.Modular.ColumnCharge

/-! # Field of all Verlinde eigenvalues and separation of S-matrix rows -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory IntermediateField
open scoped Classical
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "u" => fusionUnitClass (C := C) ℂ

/-- The compositum of the fields of all normalized columns. -/
def verlindeField : IntermediateField ℚ ℂ := ⨆ i : L, columnField r i

/-- The vacuum row recovers all the normalization factors. -/
theorem verlindeField_le_iff (K : IntermediateField ℚ ℂ) :
    verlindeField r ≤ K ↔ ∀ i j, S i j ∈ K := by
  have e (i : L) : S u i = d i := sMatrix_vacuum_over ℂ r i
  constructor
  · intro h i j
    have m (a b : L) : S a b / d a ∈ K :=
      h ((le_iSup (columnField r) a) (subset_adjoin ℚ _ ⟨b,rfl⟩))
    have du : d u = 1 := ribbonDimension_vacuum r
    have t := m u i
    rw [du,div_one,e] at t
    simpa only [div_mul_cancel₀ _ (ribbonSimpleDimension_ne_zero r i)] using K.mul_mem (m i j) t
  · intro h
    apply iSup_le
    intro i
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact K.div_mem (h i j) (e i ▸ h u i)

theorem sMatrix_mem_verlindeField (i j : L) : S i j ∈ verlindeField r :=
  (verlindeField_le_iff r _).mp le_rfl i j

end CatLib.FusionCenter

namespace CatLib.FusionCenter
open CategoryTheory
open scoped Classical

/-- Gannon–Schopieray, Lemma 4.8. The row separation argument works
over any field for which the S-matrix is invertible. -/
theorem separates_rows (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k) {i j : SimpleClass C} (n : i ≠ j) :
    ∃ l, r.sMatrix k i l ≠ r.sMatrix k j l := by
  by_contra! h
  obtain ⟨v,e⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (isUnit_sMatrix_over k r hm)
    (fun x => if x=i then 1 else 0)
  have t := congrArg (fun w => w i = w j) e
  simp [Matrix.mulVec,funext h,Ne.symm n] at t

end CatLib.FusionCenter
