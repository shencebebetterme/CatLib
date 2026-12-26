/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, TensorCat.ModuleCategory.
-/
module
/-
Module categories over linear monoidal categories: bilinear actions, module categories
over a multitensor category, exact module categories.
-/
public import CatLib.TensorCategory.ModuleCategory

@[expose] public section
open CatLib
/-! # Module categories over tensor categories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- A module category over a `k`-linear monoidal category `C` (in the source a multitensor
category over `k`): a locally finite `k`-linear abelian category `M` with an action of `C`
whose module product is bilinear on morphisms and exact in the first variable, that is, for
every object `m` of `M` the functor `c ↦ c ⊙ₗ m` from `C` to `M` preserves finite limits and
finite colimits. Local finiteness is part of the notion, as in the cited definition.

Convention: the acting category `C` is any `k`-linear monoidal category, where the source takes a multitensor category; no clause of the definition uses more of `C`.

See more: egno-tensor-categories p.152 -/
class IsModuleCategory (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] : Prop
    extends AdmitsLocallyFinite k M, ActionLinear k C M where
  preservesFiniteLimits_actionRight (m : M) : PreservesFiniteLimits (actionRight C m)
  preservesFiniteColimits_actionRight (m : M) : PreservesFiniteColimits (actionRight C m)

/-- An exact module category over `C` (in the source a multitensor category with enough
projective objects): a module category `M` over `C` such that `P ⊙ₗ m` is projective in `M`
for every projective object `P` of `C` and every object `m` of `M`.

Convention: the acting category `C` is any `k`-linear monoidal category, where the source takes a multitensor category with enough projective objects; outside that setting the source's condition is used as it stands.

See more: egno-tensor-categories p.155 -/
class IsExactModuleCategory (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] : Prop
    extends IsModuleCategory k C M where
  projective_actionObj (P : C) (m : M) (hP : Projective P) : Projective (P ⊙ₗ m)

end CatLib.TensorCategory
