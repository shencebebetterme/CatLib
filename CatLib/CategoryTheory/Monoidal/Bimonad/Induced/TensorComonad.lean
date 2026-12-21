/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:06:18 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The comonad of left comodules over a comonoid object -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
open scoped ComonObj

def tensorComonad (K : C) [ComonObj K] : Comonad C where
  toFunctor := tensorLeft K
  «ε» := {
    app X := ε[K] ▷ X ≫ (λ_ X).hom
    naturality {X Y} f := by
      change K ◁ f ≫ ε[K] ▷ Y ≫ (λ_ Y).hom = (ε[K] ▷ X ≫ (λ_ X).hom) ≫ f
      rw [whisker_exchange_assoc,leftUnitor_naturality,assoc] }
  δ := {
    app X := Δ[K] ▷ X ≫ (α_ K K X).hom
    naturality {X Y} f := by
      change K ◁ f ≫ Δ[K] ▷ Y ≫ (α_ K K Y).hom = (Δ[K] ▷ X ≫ (α_ K K X).hom) ≫ K ◁ K ◁ f
      rw [whisker_exchange_assoc,associator_naturality_right,assoc] }
  coassoc X := by
    change (Δ[K] ▷ X ≫ (α_ K K X).hom) ≫ K ◁ (Δ[K] ▷ X ≫ (α_ K K X).hom) =
      (Δ[K] ▷ X ≫ (α_ K K X).hom) ≫ Δ[K] ▷ (K ⊗ X) ≫ (α_ K K (K ⊗ X)).hom
    calc
      _ = 𝟙 _ ⊗≫ (Δ[K] ≫ K ◁ Δ[K]) ▷ X ⊗≫ 𝟙 (K ⊗ K ⊗ K ⊗ X) := by monoidal
      _ = _ := by rw [ComonObj.comul_assoc]; monoidal
  left_counit X := by
    change (Δ[K] ▷ X ≫ (α_ K K X).hom) ≫ ε[K] ▷ (K ⊗ X) ≫ (λ_ (K ⊗ X)).hom = 𝟙 _
    calc
      _ = (Δ[K] ≫ ε[K] ▷ K) ▷ X ⊗≫ 𝟙 (K ⊗ X) := by monoidal
      _ = _ := by rw [ComonObj.counit_comul]; monoidal
  right_counit X := by
    change (Δ[K] ▷ X ≫ (α_ K K X).hom) ≫ K ◁ (ε[K] ▷ X ≫ (λ_ X).hom) = 𝟙 _
    calc
      _ = (Δ[K] ≫ K ◁ ε[K]) ▷ X ⊗≫ 𝟙 (K ⊗ X) := by monoidal
      _ = _ := by rw [ComonObj.comul_counit]; monoidal

end CatLib.Bimonad.Induced
