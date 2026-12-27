/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:13:51 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearThree.IntegralRows
public import CatLib.Models.WZW.Multiplicity
public import CatLib.Classification.Modular.PrimeData
public import CatLib.FusionCategory.Grothendieck.Restriction

@[expose] public section

/-! # The integral sector of W(sl₃,4) -/

noncomputable section
namespace CatLib.WZW.SpecialLinearThree
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

abbrev S := W typeA 4
def labels : Fin 15 ≃ SimpleClass S := weights.trans (quantumModel typeA 4).labels

local instance numbered : Fintype (SimpleClass S) := Fintype.ofEquiv _ labels

theorem labels_eq (i : Fin 15) : labels i = (quantumModel typeA 4).labels (weight i) := rfl

theorem labels_zero : labels 0 = fusionUnitClass ℂ := by
  rw [labels_eq, show weight 0 = Weight.vacuum typeA 4 by decide +kernel]
  exact quantumModel_labels_vacuum typeA 4

theorem vector_fusion (i j : Fin 15) :
    categoryTable ℂ labels 5 i j = if j ∈ successors i then 1 else 0 := by
  apply Nat.cast_injective (R := ℂ)
  refine Eq.trans (quantumModel_rep_finrank typeA 4 (weight 5) (weight i) (weight j)) ?_
  rw [vector]
  refine (TypeA.vector_verlinde (n := 2) (k := 4) (by decide) (by decide)
    (weight i) (weight j)).trans ?_
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact if_congr (step_iff i j) rfl rfl

theorem integral_fusion (i j : Fin 5) (l : Fin 15) :
    categoryTable ℂ labels (integralIndex i) (integralIndex j) l =
      if h : l.val < 5 then RankFive.table .adjointSU3Level4 i j ⟨l.val,h⟩ else 0 := by
  have h := categoryTable_laws ℂ labels
  rw [← labels_zero, Equiv.symm_apply_apply] at h
  exact integral_fusion_of_vector h vector_fusion i j l

def inclusion : Fin 5 ↪ Fin 15 where
  toFun := integralIndex
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h)

def integralSupport := (Finset.univ.map inclusion).map labels.toEmbedding

theorem mem_integralSupport (i : Fin 15) : labels i ∈ integralSupport ↔ i ∈ Finset.univ.map inclusion := by
  simp [integralSupport]

/-- The full fusion subcategory on weights of trivial central character. -/
def integral : ClosedSimpleClasses ℂ S := by
  refine ClosedSimpleClasses.ofMultiplication integralSupport ?_ ?_
  · rw [← labels_zero, mem_integralSupport]
    exact Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩
  · intro a b c ha hb h
    obtain ⟨i,rfl⟩ := labels.surjective a
    obtain ⟨j,rfl⟩ := labels.surjective b
    obtain ⟨l,rfl⟩ := labels.surjective c
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ((mem_integralSupport i).mp ha)
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp ((mem_integralSupport j).mp hb)
    change categoryTable ℂ labels (integralIndex a) (integralIndex b) l ≠ 0 at h
    rw [integral_fusion] at h
    split at h
    · next hl => exact (mem_integralSupport l).mpr (Finset.mem_map.mpr ⟨⟨l.val, hl⟩, Finset.mem_univ _, rfl⟩)
    · exact (h rfl).elim

theorem integral_mem (a : Label) :
    integral.mem ((quantumModel typeA 4).labels a) ↔ a.val 0 % 3 = a.val 1 % 3 := by
  obtain ⟨i,rfl⟩ := weights.surjective a
  change labels i ∈ integralSupport ↔ (weight i).val 0 % 3 = (weight i).val 1 % 3
  rw [mem_integralSupport, integral_iff]
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    exact j.isLt
  · exact fun h => Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,rfl⟩

abbrev Integral := integral.Category

instance integralFusion : FusionCategory ℂ Integral := integral.fusionCategory
instance integralBraiding : BraidedCategory Integral := integral.property.fullBraidedSubcategory

def integralLabels : Fin 5 ≃ SimpleClass Integral :=
  integral.restrictedLabels labels inclusion mem_integralSupport

theorem integral_table :
    categoryTable ℂ integralLabels = RankFive.table .adjointSU3Level4 := by
  rw [integralLabels, ClosedSimpleClasses.categoryTable_restrictedLabels]
  funext i j l
  exact (integral_fusion i j (integralIndex l)).trans (dite_eq_left l.isLt)

end CatLib.WZW.SpecialLinearThree
