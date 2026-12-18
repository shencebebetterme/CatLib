/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:06:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.PerfectEvaluation
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Integrals from perfect associative pairings -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : C}
  {m : A ⊗ A ⟶ A} {u : 𝟙_ C ⟶ A} {e : A ⟶ 𝟙_ C} {l : B ⟶ 𝟙_ C}
  (he : m ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom) (hu : u ≫ e = 𝟙 _)

/-- Right invariant elements with arbitrary parameter T. -/
def RightInvariant (r : B ⊗ A ⟶ B) (e : A ⟶ 𝟙_ C) {T : C} (t : T ⟶ B) : Prop :=
  t ▷ A ≫ r = T ◁ e ≫ (ρ_ T).hom ≫ t

/-- Left invariant elements with arbitrary parameter T. -/
def LeftInvariant (r : A ⊗ B ⟶ B) (e : A ⟶ 𝟙_ C) {T : C} (t : T ⟶ B) : Prop :=
  A ◁ t ≫ r = e ▷ T ≫ (λ_ T).hom ≫ t

include he hu in
/-- Evaluation on a Frobenius functional identifies right invariant
elements with scalar-valued maps, naturally in the parameter. -/
theorem right_universal {r : B ⊗ A ⟶ B}
    (ha : r ▷ A ≫ r = (α_ B A A).hom ≫ B ◁ m ≫ r)
    (hr : B ◁ u ≫ r = (ρ_ B).hom)
    (h : PerfectEvaluation (r ≫ l)) {T : C} (g : T ⟶ 𝟙_ C) :
    ∃! t : T ⟶ B, RightInvariant r e t ∧ t ≫ l = g := by
  obtain ⟨t,ht⟩ := (h T).surjective (T ◁ e ≫ (ρ_ T).hom ≫ g)
  change t ▷ A ≫ r ≫ l = _ at ht
  have tl : t ≫ l = g := by
    apply (cancel_epi (ρ_ T).hom).mp
    calc
      _ = T ◁ u ≫ t ▷ A ≫ r ≫ l := by rw [whisker_exchange_assoc, ← assoc (B ◁ u), hr]; monoidal
      _ = _ := by rw [ht, ← whiskerLeft_comp_assoc, hu, whiskerLeft_id, id_comp]
  refine ⟨t, ⟨?_,tl⟩, ?_⟩
  · apply (h (T ⊗ A)).injective
    dsimp only
    rw [comp_whiskerRight, assoc, ← assoc (r ▷ A), ha, assoc, assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, ht, ← whiskerLeft_comp_assoc, he,
      comp_whiskerRight, comp_whiskerRight, assoc, assoc, ht]
    rw [tensorHom_def]
    monoidal
  · rintro x ⟨hx,hxl⟩
    apply (h T).injective
    dsimp only
    rw [ht, ← assoc, (show x ▷ A ≫ r = _ from hx), assoc, assoc, hxl]

/-- The universal property of an evaluation, with the parameter at the right. -/
theorem perfect_left (p : ExactPairing B A) (T : C) :
    Function.Bijective (fun t : T ⟶ B => A ◁ t ≫ p.evaluation') := by
  let := p
  let i := (ρ_ B).symm.homToEquiv.trans (tensorLeftHomEquiv T B A (𝟙_ C)).symm
  convert i.bijective using 1
  funext t
  change A ◁ t ≫ ε_ B A = A ◁ (t ≫ (ρ_ B).inv) ≫ (α_ A B (𝟙_ C)).inv ≫
    ε_ B A ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom
  monoidal

include he hu in
theorem left_universal {r : A ⊗ B ⟶ B}
    (ha : A ◁ r ≫ r = (α_ A A B).inv ≫ m ▷ B ≫ r)
    (hr : u ▷ B ≫ r = (λ_ B).hom)
    (h : ∀ T, Function.Bijective (fun t : T ⟶ B => A ◁ t ≫ r ≫ l)) {T : C} (g : T ⟶ 𝟙_ C) :
    ∃! t : T ⟶ B, LeftInvariant r e t ∧ t ≫ l = g := by
  obtain ⟨t,ht⟩ := (h T).surjective (e ▷ T ≫ (λ_ T).hom ≫ g)
  change A ◁ t ≫ r ≫ l = _ at ht
  have tl : t ≫ l = g := by
    apply (cancel_epi (λ_ T).hom).mp
    calc
      _ = u ▷ T ≫ A ◁ t ≫ r ≫ l := by rw [← whisker_exchange_assoc, ← assoc (u ▷ B), hr]; monoidal
      _ = _ := by rw [ht, ← comp_whiskerRight_assoc, hu, id_whiskerRight, id_comp]
  refine ⟨t, ⟨?_,tl⟩, ?_⟩
  · apply (h (A ⊗ T)).injective
    dsimp only
    rw [whiskerLeft_comp, assoc, ← assoc (A ◁ r), ha, assoc, assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, ht, ← comp_whiskerRight_assoc,
      he, whiskerLeft_comp, whiskerLeft_comp, assoc, assoc, ht]
    rw [tensorHom_def']
    monoidal
  · rintro x ⟨hx,hxl⟩
    apply (h T).injective
    dsimp only
    rw [ht, ← assoc, (show A ◁ x ≫ r = _ from hx), assoc, assoc, hxl]

end CatLib.FusionCenter.Integrals
