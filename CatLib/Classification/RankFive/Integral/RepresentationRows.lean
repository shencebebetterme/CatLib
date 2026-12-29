/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:50:04 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral
public import CatLib.Classification.BraidedModels
public import CatLib.FusionRing.Table.PositiveCharacter

/-! # Simple dimensions and stabilizers in the integral rank-five tables

The five ordinary nonpointed group rows with trivial center all have
diagonal support. Their positive ribbon structures are therefore unique.
-/

@[expose] public section
namespace CatLib.RankFive.IntegralRule
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

/-- In the fixed numbering of the rank-five registry. -/
def degrees : IntegralRule → Fin 5 → ℕ
  | .vecC5 => ![1,1,1,1,1]
  | .tyKlein => ![1,1,1,1,2]
  | .repD14 => ![1,1,2,2,2]
  | .repAffine20 => ![1,1,1,1,4]
  | .repFrobenius21 => ![1,1,1,3,3]
  | .repS4 => ![1,1,2,3,3]
  | .repA5 => ![1,3,3,4,5]

theorem dimension_character (r : IntegralRule) :
    r.table.DimensionCharacter (fun i => (r.degrees i : ℝ)) := by
  have eq : (∀ i, 0 < r.degrees i) ∧ ∀ i j, r.degrees i * r.degrees j =
      ∑ l, r.table i j l * r.degrees l := by cases r <;> decide +kernel
  exact ⟨fun i => by exact_mod_cast eq.1 i,fun i j => by exact_mod_cast eq.2 i j⟩

theorem diagonal (r : IntegralRule) (p : r ≠ .vecC5) (q : r ≠ .tyKlein) :
    r.table.DiagonalSupport := by
  unfold FusionTable.DiagonalSupport
  cases r <;> first | contradiction | decide +kernel

variable (r : IntegralRule) {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = r.table)
include h

theorem dimension (i : Fin 5) : fusionFPDim ℂ (e i).rep = r.degrees i := by
  rw [← categoryTable_fpDim ℂ e,h,r.dimension_character.fpDim_eq]

theorem total : fusionGlobalFPDim (C := C) ℂ = r.order := by
  rw [← categoryTable_globalFPDim ℂ e,h,r.global_dimension]

theorem invertible_iff (i : Fin 5) : IsTensorInvertible (e i).rep ↔ r.degrees i = 1 := by
  constructor
  · intro hi
    have d := fusionFPDim_rep_of_invertible ℂ _ hi
    rw [r.dimension h] at d
    exact_mod_cast d
  · intro di
    exact tensorInvertible_of_fusionFPDim_sq ℂ (e i) (by simp [r.dimension h,di])

theorem occurs (i j l : Fin 5) (p : r.table i j l ≠ 0) :
    ∃ f : (e l).rep ⟶ (e i).rep ⊗ (e j).rep, f ≠ 0 := by
  have pos : 0 < categoryTable ℂ e i j l := by rw [h]; exact Nat.pos_of_ne_zero p
  exact Module.finrank_pos_iff_exists_ne_zero.mp pos

theorem tensor_line (i j l : Fin 5) (d : r.degrees i = 1) (p : r.table i j l ≠ 0) :
    Nonempty ((e i).rep ⊗ (e j).rep ≅ (e l).rep) := by
  obtain ⟨f,nz⟩ := r.occurs h i j l p
  let := ((r.invertible_iff h i).mpr d).isEquivalence_tensorLeft
  let : Simple ((e i).rep ⊗ (e j).rep) := simple_obj (tensorLeft (e i).rep) _
  let := isIso_of_hom_simple nz
  exact ⟨(asIso f).symm⟩

theorem pointed_fixes (j : Fin 5)
    (fixes : ∀ i, r.degrees i = 1 → r.table i j j ≠ 0)
    (x : SimpleClass C) (inv : IsTensorInvertible x.rep) :
    Nonempty (x.rep ⊗ (e j).rep ≅ (e j).rep) := by
  obtain ⟨i,rfl⟩ := e.surjective x
  have d := (r.invertible_iff h i).mp inv
  exact r.tensor_line h i j j d (fixes i d)

variable [BraidedCategory C]

theorem exists_positive :
    letI := BraidedFusionCategory.ofExisting ℂ C
    ∃ s : RibbonStructure C, PositiveRibbon s := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let := Fintype.ofEquiv (Fin 5) e
  apply pseudoUnitary_iff_positiveRibbon.mp
  apply IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
  exact ⟨r.order,by rw [Int.cast_natCast,r.total h]⟩

theorem positive (p : r ≠ .vecC5) (q : r ≠ .tyKlein) (s : RibbonStructure C) :
    letI := BraidedFusionCategory.ofExisting ℂ C
    PositiveRibbon s := by
  let := (r.diagonal p q).unique_pivot h
  let := RibbonStructure.subsingleton_of_unique_pivot C
  obtain ⟨t,ht⟩ := r.exists_positive h
  exact Subsingleton.elim t s ▸ ht

end CatLib.RankFive.IntegralRule
