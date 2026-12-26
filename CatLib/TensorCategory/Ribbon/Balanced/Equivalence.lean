/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Balanced.Functor
public import Mathlib.CategoryTheory.Linear.LinearFunctor

@[expose] public section
/-!
# Equivalences of linear ribbon categories

Two linear ribbon categories are ribbon tensor equivalent if some linear ribbon functor between
them is an equivalence of categories.
-/

universe w v₁ v₂ u₁ u₂

namespace CatLib.FusionCategory

open CategoryTheory

/-- Two `k`-linear ribbon categories are ribbon tensor equivalent if there is a `k`-linear
monoidal functor between them which respects braidings and twists and is an equivalence of
categories.

-/
def RibbonTensorEquivalent (k : Type w) [Semiring k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonStructure C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [RibbonStructure D] : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Monoidal),
    IsRibbonFunctor F ∧ F.Additive ∧ Functor.Linear k F ∧ F.IsEquivalence

end CatLib.FusionCategory
