/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.ConcreteCategory.Bundled

@[expose] public section
universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

open scoped Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

namespace StrongTrans

end StrongTrans

def IsEquivalence (F : A ⥤ᵖ B) : Prop :=
  ∃ G : B ⥤ᵖ A, Bicategory.Equivalent (B ⥤ᵖ B) (Pseudofunctor.id B) (G.comp F) ∧
    Bicategory.Equivalent (A ⥤ᵖ A) (Pseudofunctor.id A) (F.comp G)

end CategoryTheory.Pseudofunctor

namespace CategoryTheory

namespace Bicat

end Bicat

end CategoryTheory
