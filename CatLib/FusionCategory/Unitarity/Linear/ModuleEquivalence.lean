/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Module.ModuleFunctors
public import CatLib.CategoryTheory.Semisimple.Schur
public import CatLib.TensorCategory.UnitaryModule
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

@[expose] public section
open CatLib
/-!
# Unitary equivalences of module categories

Let a monoidal category `C` act on two dagger categories `M` and `N`. A `C`-module functor is a
functor `F : M ⥤ N` with coherent natural isomorphisms between `c ⊙ F m` and `F (c ⊙ m)`,
Mathlib's `Functor.LeftLinear`. It is a unitary module equivalence when it is a dagger functor,
linear and an equivalence of categories, and these isomorphisms are unitary.

## Main definitions

* `CatLib.TensorCategory.IsUnitaryModuleEquivalence C F`: the module functor `F` is a unitary module
  equivalence.
-/

universe v₀ u₀ v₁ u₁ v₂ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

section Linear
variable (k C M : Type*) [Field k] [Category* C] [Category* M]
  [MonoidalCategory C] [Abelian C] [Linear k C] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]

/-- The exact, linear action also gives the unbundled module-category laws. -/
theorem IsModuleCategory.ofExisting : CatLib.TensorCategory.IsModuleCategory k C M where
  toAdmitsLocallyFinite := AdmitsLocallyFinite.ofExisting (C := M) k
  add_actionHomLeft {_ _} f g m := by
    let := Functor.additive_of_preserves_binary_products (actionRight C m)
    exact (actionRight C m).map_add
  actionHomRight_add X {_ _} f g := (actionLeft M X).map_add
  smul_actionHomLeft r {_ _} f m := (actionRight C m).map_smul r f
  actionHomRight_smul r X {_ _} f := (actionLeft M X).map_smul r f
  preservesFiniteLimits_actionRight := LinearModuleCategory.leftExact_right (k := k)
  preservesFiniteColimits_actionRight := LinearModuleCategory.rightExact_right (k := k)

end Linear

/-- Upgrade an exact linear dagger action using a finite semisimple
decomposition of each module object. -/
theorem IsUnitaryModuleCategory.ofExisting (C M : Type*) [Category* C] [Category* M]
    [Abelian C] [Linear ℂ C] [MonoidalCategory C] [AdmitsFusion ℂ C] [DaggerCategory C]
    [DaggerLinear C] [IsUnitaryFusion C]
    [Abelian M] [Linear ℂ M] [DaggerCategory M] [DaggerLinear M] [PositiveDagger M]
    [MonoidalLeftAction C M] [Unitary.Modules.DaggerAction C M] [FiniteAbelianCategory ℂ M]
    [LinearModuleCategory C M ℂ] (s : ∀ m : M, IsFiniteSemisimple m) :
    IsUnitaryModuleCategory C M where
  toIsModuleCategory := IsModuleCategory.ofExisting ℂ C M
  finite_semisimple := ⟨AdmitsFiniteAbelian.ofExisting (C := M) ℂ,
    (HasSchurDecomposition.ofAbelian s).toHasSimpleBiproducts⟩
  positive := inferInstance

/-- A module functor `F : M ⥤ N` between dagger categories with an action of the monoidal
category `C` is a **unitary module equivalence** when it is `ℂ`-linear, an equivalence of
categories, commutes with the daggers, and every structure isomorphism is unitary: the adjoint of
`μₗ : c ⊙ F m ⟶ F (c ⊙ m)` is its inverse `δₗ`.

See more: reutter-uniqueness-unitary-structure p.7
Convention: the source asks for a ∗-equivalence of the underlying categories, which for semisimple C*-categories is the same as a dagger functor that is an equivalence (the source's p.10); the actions are arbitrary, unitary module categories being the case meant. -/
def IsUnitaryModuleEquivalence (C : Type u₀) [Category.{v₀} C] [MonoidalCategory C]
    {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M] [DaggerLinear M]
    [MonoidalLeftAction C M] {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear ℂ N]
    [DaggerCategory N] [DaggerLinear N] [MonoidalLeftAction C N] (F : M ⥤ N) [F.LeftLinear C] : Prop :=
  F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧ CatLib.Unitary.PreservesDagger F ∧
    ∀ (c : C) (m : M), IsUnitaryIso (Functor.LeftLinear.μₗIso F c m)

end CatLib.TensorCategory
