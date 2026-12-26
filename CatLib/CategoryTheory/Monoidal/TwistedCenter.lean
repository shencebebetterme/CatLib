/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Center.lean
  Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison
-/
public import Mathlib.CategoryTheory.Monoidal.Functor

@[expose] public section
universe u v

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {T : Type u} [Category.{v} T] [MonoidalCategory T]

structure TwistedHalfBraiding (Φ : T ⥤ T) [Φ.Monoidal] (X : T) where
  β : ∀ U, X ⊗ U ≅ Φ.obj U ⊗ X
  monoidal : ∀ U U', (β (U ⊗ U')).hom = (α_ _ _ _).inv ≫ ((β U).hom ▷ U') ≫ (α_ _ _ _).hom ≫
    (Φ.obj U ◁ (β U').hom) ≫ (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ Φ U U' ▷ X)
  naturality : ∀ {U U'} (f : U ⟶ U'), (X ◁ f) ≫ (β U').hom = (β U).hom ≫ (Φ.map f ▷ X)

def TwistedCenter (Φ : T ⥤ T) [Φ.Monoidal] : Type (max u v) := Σ X : T, TwistedHalfBraiding Φ X

def Functor.monoidalPow (F : T ⥤ T) : ℕ → T ⥤ T
  | 0 => 𝟭 T
  | m + 1 => F.monoidalPow m ⋙ F

instance Functor.monoidalPow.monoidal (F : T ⥤ T) [F.Monoidal] : ∀ m, (F.monoidalPow m).Monoidal
  | 0 => inferInstanceAs (𝟭 T).Monoidal
  | m + 1 => letI := monoidal F m; inferInstanceAs (F.monoidalPow m ⋙ F).Monoidal

end CategoryTheory
