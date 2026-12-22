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

open scoped ComplexConjugate

/-- The Verlinde field is real exactly when all simple objects are self-dual. -/
theorem verlindeField_real_iff {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] (r : RibbonStructure C) (hm : r.IsModular ℂ) :
    (∀ z ∈ verlindeField r, conj z = z) ↔ ∀ i : SimpleClass C, fusionDualClass ℂ i = i := by
  let : Fintype (SimpleClass C) := @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := ℂ) (C := C))
  constructor
  · intro h i
    by_contra ne
    obtain ⟨j,n⟩ := separates_rows ℂ r hm ne
    exact n ((sMatrix_dual_left r i j).trans (h _ (sMatrix_mem_verlindeField r i j)))
  · intro h
    let K : IntermediateField ℚ ℂ := {
      carrier := {z | conj z = z}
      zero_mem' := map_zero _
      one_mem' := map_one _
      add_mem' := fun {a b} ha hb => (map_add _ a b).trans (congrArg₂ _ ha hb)
      mul_mem' := fun {a b} ha hb => (map_mul _ a b).trans (congrArg₂ _ ha hb)
      inv_mem' := fun {a} ha => (map_inv₀ _ a).trans (congrArg Inv.inv ha)
      algebraMap_mem' := fun x => by simp }
    have le : verlindeField r ≤ K := by
      apply (verlindeField_le_iff r K).mpr
      intro i j
      change conj _ = _
      rw [← sMatrix_dual_left, h]
    exact fun _ hz => le hz

end CatLib.FusionCenter
