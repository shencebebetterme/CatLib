/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:17:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleFunctors

/-! # Identity and composition of module equivalences -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace ModuleEquivalence
variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  {N P : Type*} [Category* N] [Category* P] [MonoidalLeftAction C N] [MonoidalLeftAction C P]

/-- The identity equivalence of `M` has identity action comparisons. -/
def refl : ModuleEquivalence C M M where
  toModuleFunctor := ModuleFunctor.id C M
  isEquivalence := inferInstanceAs (𝟭 M).IsEquivalence

variable {C M}

/-- Composition of module equivalences, with the composite lineator
`X ⊙ G(Fm) ≅ G(X ⊙ Fm) ≅ G(F(X ⊙ m))`. -/
def trans (F : ModuleEquivalence C M N) (G : ModuleEquivalence C N P) :
    ModuleEquivalence C M P where
  toModuleFunctor := F.toModuleFunctor.comp G.toModuleFunctor
  isEquivalence := inferInstanceAs (F.toFunctor ⋙ G.toFunctor).IsEquivalence

end ModuleEquivalence

end CatLib
