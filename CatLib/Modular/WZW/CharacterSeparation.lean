/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:47:59 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterTriangular
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # The actual WZW characters separate all shifted alcove labels

Unitriangularity gives a basis of the finite function space without
assuming equality with individual Weyl characters or nonvanishing of
the dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open Module Submodule
open scoped Classical
set_option backward.isDefEq.respectTransparency false

private theorem span_unitriangular {J : Type} [Fintype J] (H : J → ℤ)
    (p : Basis J ℂ (J → ℂ)) (f : J → J → ℂ)
    (h : ∀ a, ∃ c : J → ℂ, c a = 1 ∧ (∀ b, b ≠ a → H a ≤ H b → c b = 0) ∧
      f a = ∑ b, c b • p b) : ⊤ ≤ span ℂ (Set.range f) := by
  let S := span ℂ (Set.range f)
  rw [← p.span_eq]
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  change p a ∈ S
  by_contra ha
  let s := Finset.univ.filter (fun i => p i ∉ S)
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s H
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩⟩
  obtain ⟨c,hc,hc',he⟩ := h i
  have hs : ∑ j ∈ Finset.univ.erase i, c j • p j ∈ S := by
    refine S.sum_mem fun j hj => ?_
    by_cases hji : p j ∈ S
    · exact S.smul_mem _ hji
    · have hj' := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji⟩)
      rw [hc' _ (Finset.ne_of_mem_erase hj) hj', zero_smul]
      exact S.zero_mem
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hc, one_smul] at he
  have hf : f i ∈ S := subset_span (Set.mem_range_self i)
  rw [he] at hf
  exact (Finset.mem_filter.mp hi).2 ((S.add_mem_iff_left hs).mp hf)

namespace DynkinType
variable (t : DynkinType) (k : ℕ)

theorem actualCharacter_span :
    ⊤ ≤ span ℂ (Set.range (Weight.actualCharacter (t := t) (k := k))) :=
  span_unitriangular (fun a => t.height a.degree) (t.characterBasis k)
    Weight.actualCharacter Weight.actualCharacter_triangular

/-- The character transform computed from the actual graded modules. -/
def actualCharacterBasis : Basis (Weight t k) ℂ (Weight t k → ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank Weight.actualCharacter (t.actualCharacter_span k)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

@[simp] theorem actualCharacterBasis_apply (a : Weight t k) :
    t.actualCharacterBasis k a = a.actualCharacter := by simp [actualCharacterBasis]

/-- Rows are indexed by the highest label of the probing module and
columns by the evaluation point. -/
def actualCharacterMatrix : Matrix (Weight t k) (Weight t k) ℂ :=
  Matrix.of Weight.actualCharacter

theorem actualCharacterMatrix_isUnit : IsUnit (t.actualCharacterMatrix k) :=
  by
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    rw [show (t.actualCharacterMatrix k).row = ⇑(t.actualCharacterBasis k) from
      funext fun i => (t.actualCharacterBasis_apply k i).symm]
    exact (t.actualCharacterBasis k).linearIndependent

end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ}

theorem actualCharacter_separates {b c : Weight t k}
    (h : ∀ a : Weight t k, a.actualCharacter b = a.actualCharacter c) : b = c := by
  have he (f : Weight t k → ℂ) : f b = f c := by
    rw [← (t.actualCharacterBasis k).sum_repr f]
    simp only [Finset.sum_apply, Pi.smul_apply, DynkinType.actualCharacterBasis_apply, h]
  by_contra hne
  simpa [hne] using he (fun a => if a = c then 1 else 0)

theorem exists_character_ne {b c : Weight t k} (h : b ≠ c) :
    ∃ a : Weight t k, a.actualCharacter b ≠ a.actualCharacter c := by
  by_contra! he
  exact h (actualCharacter_separates he)

end Weight
end CatLib.WZW
