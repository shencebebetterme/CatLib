/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
1-morphisms into an object split off by an adjunction, as modules over its monad.
-/
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

@[expose] public section
/-! # 1-morphisms into the target of a split counit -/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a Y z z' : B} {l : a ⟶ Y} {rr : Y ⟶ a}

/-- The action of `l ≫ rr` on a composite with `rr`. -/
def rightAct (ε : rr ≫ l ⟶ 𝟙 Y) (g : z ⟶ Y) : (g ≫ rr) ≫ l ≫ rr ⟶ g ≫ rr :=
  𝟙 _ ⊗≫ g ◁ ε ▷ rr ⊗≫ 𝟙 _

variable {ε : rr ≫ l ⟶ 𝟙 Y} {σ : 𝟙 Y ⟶ rr ≫ l}

/-- 2-morphisms into `Y` agree as soon as they agree after `rr`. -/
theorem eq_of_whiskerRight_eq_of_counit (h : σ ≫ ε = 𝟙 _) {g g' : z ⟶ Y} {γ γ' : g ⟶ g'}
    (e : γ ▷ rr = γ' ▷ rr) : γ = γ' := by
  have key (t : g ⟶ g') :
      t = 𝟙 _ ⊗≫ g ◁ σ ⊗≫ (t ▷ rr) ▷ l ⊗≫ g' ◁ ε ⊗≫ 𝟙 _ := by
    symm
    calc 𝟙 _ ⊗≫ g ◁ σ ⊗≫ (t ▷ rr) ▷ l ⊗≫ g' ◁ ε ⊗≫ 𝟙 _
        = 𝟙 _ ⊗≫ g ◁ σ ⊗≫ (t ▷ (rr ≫ l) ≫ g' ◁ ε) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ g ◁ (σ ≫ ε) ⊗≫ t ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = t := by rw [h]; bicategory
  rw [key γ, key γ', e]

/-- 2-morphisms of the composites commuting with the actions come from 2-morphisms into `Y`. -/
theorem exists_whiskerRight_eq_of_rightAct (h : σ ≫ ε = 𝟙 _) {g g' : z ⟶ Y}
    (f : g ≫ rr ⟶ g' ≫ rr) (hf : f ▷ (l ≫ rr) ≫ rightAct ε g' = rightAct ε g ≫ f) :
    ∃ γ : g ⟶ g', γ ▷ rr = f := by
  refine ⟨𝟙 _ ⊗≫ g ◁ σ ⊗≫ f ▷ l ⊗≫ g' ◁ ε ⊗≫ 𝟙 _, ?_⟩
  calc (𝟙 g ⊗≫ g ◁ σ ⊗≫ f ▷ l ⊗≫ g' ◁ ε ⊗≫ 𝟙 g') ▷ rr
      = 𝟙 _ ⊗≫ g ◁ σ ▷ rr ⊗≫ (f ▷ (l ≫ rr) ≫ rightAct ε g') ⊗≫ 𝟙 _ := by
        rw [rightAct]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ σ ▷ rr ⊗≫ (rightAct ε g ≫ f) ⊗≫ 𝟙 _ := by rw [hf]
    _ = 𝟙 _ ⊗≫ g ◁ (σ ≫ ε) ▷ rr ⊗≫ f ⊗≫ 𝟙 _ := by rw [rightAct]; bicategory
    _ = f := by rw [h]; bicategory

end CategoryTheory.Bicategory

end
