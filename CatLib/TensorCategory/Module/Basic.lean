/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:33:30 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Monoidal actions and internal Homs

For a left action of C on M write X ⊙ₗ m for the translate of m by X.
The representing identity Hom(X,[m,n]) ≃ Hom(X ⊙ₗ m,n) uses only the
action. See EGNO, *Tensor Categories*, §§7.5 and 7.9.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

variable (C : Type*) [Category* C] [MonoidalCategory C]
variable {M N : Type*} [Category* M] [Category* N] [MonoidalLeftAction C M]
  [MonoidalLeftAction C N]

open MonoidalLeftAction

/-- A full subcategory on objects satisfying `S` is a module subcategory when
acting on any of its objects `m` by any `X : C` gives another such object. -/
def IsModuleSubcategory (S : ObjectProperty M) : Prop :=
  ∀ (X : C) (m : M), S m → S (X ⊙ₗ m)

/-- A natural transformation `a` between module functors `F` and `G` respects
the action if its component at `X ⊙ₗ m` intertwines their two lineators. -/
def IsModuleNatTrans {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C] (a : F ⟶ G) : Prop :=
  ∀ (X : C) (m : M), Functor.LaxLeftLinear.μₗ F X m ≫ a.app (X ⊙ₗ m) =
    X ⊴ₗ a.app m ≫ Functor.LaxLeftLinear.μₗ G X m

/-- The left action of `C` on `M` satisfies the exactness condition (7.5.1)
if each projective object `P` of `C` sends every object of `M` to a projective. -/
def IsExactModuleAction (M : Type*) [Category* M] [MonoidalLeftAction C M] : Prop :=
  ∀ (P : C), Projective P → ∀ m : M, Projective (P ⊙ₗ m)

/-- If the unit of `C` is projective, exactness of its action on `M` is equivalent
to projectivity of every object of `M` (the argument in Example 7.5.4). -/
theorem isExactModuleAction_iff_of_projective_unit [h : Projective (𝟙_ C)] :
    IsExactModuleAction C M ↔ ∀ m : M, Projective m := by
  constructor
  · intro hM m
    exact Projective.of_iso (λₗ[C] m) (hM _ h m)
  · intro hM _ _ m
    exact hM _

/-- An object `H` represents the internal Hom `[m,n]` via bijections
`Hom_C(X,H) ≃ Hom_M(X ⊙ₗ m,n)` natural in `X`. -/
abbrev ModuleInternalHom (m n : M) (H : C) :=
  ((MonoidalLeftAction.actionRight C m).op ⋙ yoneda.obj n).RepresentableBy H

/-- Evaluation `ev : H ⊙ₗ m ⟶ n` is the image of `𝟙 H` under the representing bijection.
The image of any `f : X ⟶ H` is then `ev ∘ (f ⊵ₗ m)`. -/
def ModuleInternalHom.eval {m n : M} {H : C} (h : ModuleInternalHom C m n H) :
    H ⊙ₗ m ⟶ n := h.homEquiv (𝟙 H)

end CatLib
