/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:50:04 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.IntegralCharacter
public import CatLib.Classification.RankFive.Integral.DegreeVectors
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

theorem diagonal (r : IntegralRule) (p : r ≠ .vecC5) (q : r ≠ .tyKlein) :
    r.table.DiagonalSupport := by
  unfold FusionTable.DiagonalSupport
  cases r <;> first | contradiction | decide +kernel

variable (r : IntegralRule) {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = r.table)
include h

theorem dimension (i : Fin 5) : fusionFPDim ℂ (e i).rep = r.degrees i :=
  r.dimension_character.simple_dimension ℂ h i

theorem total : fusionGlobalFPDim (C := C) ℂ = r.order := by
  rw [← categoryTable_globalFPDim ℂ e,h,r.global_dimension]

theorem invertible_iff (i : Fin 5) : IsTensorInvertible (e i).rep ↔ r.degrees i = 1 :=
  tensorInvertible_iff_of_fpDim_nat ℂ _ (r.dimension h i)

theorem occurs (i j l : Fin 5) (p : r.table i j l ≠ 0) :
    ∃ f : (e l).rep ⟶ (e i).rep ⊗ (e j).rep, f ≠ 0 :=
  FusionTable.entry_hom ℂ h i j l p

theorem tensor_line (i j l : Fin 5) (d : r.degrees i = 1) (p : r.table i j l ≠ 0) :
    Nonempty ((e i).rep ⊗ (e j).rep ≅ (e l).rep) :=
  r.dimension_character.tensor_line ℂ h i j l d p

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
