/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:33:30 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-! # Right actions and separable algebras

A right action M ⊗ A ⟶ M and a left action A ⊗ N ⟶ N define M ⊗_A N
by a coequalizer. No braiding or commutativity assumption is needed.
See EGNO, *Tensor Categories*, §7.8.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

open CategoryTheory.Limits MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A right action `a : M ⊗ A ⟶ M` satisfies `a ∘ (id ⊗ η) = ρ_M` and
`a ∘ (a ⊗ id) = a ∘ (id ⊗ μ)` after reassociation, where `η` and `μ` are the
unit and multiplication of `A`. -/
structure RightModuleObject (A : C) [MonObj A] (M : C) where
  /-- The action consumes an algebra element on the right. -/
  act : M ⊗ A ⟶ M
  /-- Acting by the unit agrees with the right unitor. -/
  unit : M ◁ η[A] ≫ act = (ρ_ M).hom
  /-- Multiplication in `A` agrees with iterating the right action. -/
  assoc : M ◁ μ[A] ≫ act = (α_ M A A).inv ≫ act ▷ A ≫ act

/-- The relative tensor product `M ⊗_A N` is the coequalizer of
`(M ⊗ A) ⊗ N ⇉ M ⊗ N`, with parallel maps given by the right action on `M`
and the left action on `N` after reassociation. -/
noncomputable def relativeTensor {A M N : C} [MonObj A] (r : RightModuleObject A M)
    [ModObj A N] [HasCoequalizers C] : C :=
  coequalizer (r.act ▷ N) ((α_ M A N).hom ≫ M ◁ ModObj.smul (M := A) (X := N))

/-- The map `s : A ⟶ A ⊗ A` preserves both regular actions of the algebra `A`.
Multiplication acts on the outer factors of `A ⊗ A`. -/
def IsBimoduleComultiplication {A : C} [MonObj A] (s : A ⟶ A ⊗ A) : Prop :=
  μ[A] ≫ s = A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A ∧
  μ[A] ≫ s = s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

/-- An algebra `A` is separable if its multiplication has an `A`-bimodule section
`s : A ⟶ A ⊗ A` satisfying `μ ∘ s = id_A`. -/
def IsSeparableAlgebraObject (A : C) [MonObj A] : Prop :=
  ∃ s : A ⟶ A ⊗ A, IsBimoduleComultiplication s ∧ s ≫ μ[A] = 𝟙 A

/-- A coalgebra structure on the algebra `A` is Frobenius when its comultiplication
`Δ` satisfies `(μ ⊗ id) ∘ (id ⊗ Δ) = Δ ∘ μ = (id ⊗ μ) ∘ (Δ ⊗ id)` up to associators. -/
def IsFrobeniusAlgebraObject (A : C) [MonObj A] [ComonObj A] : Prop :=
  IsBimoduleComultiplication (ComonObj.comul (X := A))

end CatLib
