/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Bimodule functors between bimodule categories, and bimodule transformations between them.
-/
public import CatLib.TensorCategory.Bimodule
public import CatLib.CategoryTheory.Linear.Exact
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

@[expose] public section
/-! # Bimodule functors and bimodule transformations -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section BimoduleFunctor

variable (k : Type w) [Field k]
variable (C D : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]

/-- A bimodule functor between `C`–`D`-bimodule categories `M` and `N` whose underlying
categories are `k`-linear: a functor `M ⥤ N` that is right exact linear, together with
isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` and `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ d` that are natural and
satisfy the associativity and unit laws for each of the two actions (Mathlib's
`Functor.LeftLinear` and `Functor.RightLinear`), and that are compatible with the middle
associators: the two ways from `F ((c ⊙ₗ m) ⊙ᵣ d)` to `c ⊙ₗ (F m ⊙ᵣ d)` agree.

See more: dsps-dualizable-tensor-categories p.40 -/
structure BimoduleFunctor (M N : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N] where
  /-- The underlying functor. -/
  toFunctor : M ⥤ N
  /-- The isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` with their coherence. -/
  [leftLinear : toFunctor.LeftLinear C]
  /-- The isomorphisms `F (m ⊙ᵣ d) ≅ F m ⊙ᵣ d` with their coherence. -/
  [rightLinear : toFunctor.RightLinear D]
  isRightExactLinear : IsRightExactLinear k toFunctor
  middle : ∀ (c : C) (m : M) (d : D),
    toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ toFunctor c (m ⊙ᵣ d) ≫
        (c ⊴ₗ δᵣ toFunctor m d) =
      δᵣ toFunctor (c ⊙ₗ m) d ≫ (δₗ toFunctor c m ⊵ᵣ d) ≫
        (BimoduleCategory.middleAssocIso c (toFunctor.obj m) d).hom

end BimoduleFunctor

end CatLib.TensorCategory
