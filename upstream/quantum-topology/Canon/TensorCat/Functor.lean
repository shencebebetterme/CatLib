/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Tensor functors between linear monoidal categories, tensor equivalence and braided
tensor equivalence of categories.
-/
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
/-! # Tensor functors and tensor equivalences -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

/-- A monoidal functor `F` between `k`-linear monoidal categories is a tensor functor when
it is `k`-linear (additive, and `F (a • f) = a • F f` for scalars `a`), faithful, and exact,
meaning that it preserves finite limits and finite colimits. The monoidal structure of `F`
is the instance argument.

See more: egno-tensor-categories p.83 -/
def IsTensorFunctor (k : Type w) [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] : Prop :=
  F.Additive ∧ F.Linear k ∧ F.Faithful ∧
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F

/-- Two braided `k`-linear monoidal categories are braided equivalent when some braided
tensor functor from the first to the second is an equivalence of categories.

Convention: Definition 8.1.7 is for braided monoidal categories with no linear structure; on `k`-linear ones the equivalence is taken `k`-linear, the standard choice (Müger I p.6: equivalences of `k`-linear categories are `k`-linear; EGNO 4.2.5: tensor functors are); it is then faithful and exact.

See more: egno-tensor-categories p.213, egno-tensor-categories p.83, muger-subfactors-categories-i p.6 -/
def IsBraidedEquivalent (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor k F ∧ F.IsEquivalence

end TensorCat
