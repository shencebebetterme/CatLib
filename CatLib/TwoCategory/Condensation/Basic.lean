/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:56:13 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Tactic.CategoryTheory.BicategoricalComp
public import CatLib.TensorCategory.Module.AlgebraObjects
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Condensations in a bicategory

The horizontal product on `EndMonoidal X` is composition. In Lean's order
`f ≫ g` is the endomorphism of the source of `f`. An ordinary monad on
`X` is a `MonObj` in this monoidal category. A 2-condensation monad
need have neither a unit nor a counit. Its comultiplication is coassociative
by the two Frobenius equations and the splitting of multiplication.

See Décoppet, *The Morita Theory of Fusion 2-Categories*,
Definitions 1.2.1–1.2.3, following Gaiotto and Johnson-Freyd.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory

section Frobenius
open MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C}

/-- For maps `m : A ⊗ A ⟶ A` and `d : A ⟶ A ⊗ A` satisfying the Frobenius
relations, `m` epic implies coassociativity of `d`. Both composites after
`m` split each input and multiply the middle two outputs. -/
theorem coassoc_of_frobenius (m : A ⊗ A ⟶ A) (d : A ⟶ A ⊗ A) [Epi m]
    (l : m ≫ d = A ◁ d ≫ (α_ A A A).inv ≫ m ▷ A)
    (r : m ≫ d = d ▷ A ≫ (α_ A A A).hom ≫ A ◁ m) :
    d ≫ A ◁ d = d ≫ d ▷ A ≫ (α_ A A A).hom := by
  apply (cancel_epi m).mp
  calc
    _ = d ▷ A ⊗≫ A ◁ (m ≫ d) := by
      conv => lhs; rw [← Category.assoc, r]
      monoidal
    _ = (d ▷ A ≫ (A ⊗ A) ◁ d) ⊗≫ (A ◁ m) ▷ A ⊗≫ 𝟙 _ := by rw [l]; monoidal
    _ = A ◁ d ⊗≫ (m ≫ d) ▷ A ⊗≫ 𝟙 _ := by rw [← whisker_exchange, r]; monoidal
    _ = _ := by
      conv => rhs; rw [← Category.assoc m, l]
      monoidal

end Frobenius

open Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {X Y : B} {e : X ⟶ X}

/-- A 2-condensation monad on `X` with underlying 1-morphism `e` is a
nonunital special Frobenius object in `EndMonoidal X`. The law
`comul ≫ mul = 𝟙 e` makes coassociativity redundant. -/
structure CondensationMonad (e : X ⟶ X) where
  /-- The multiplication contracts two successive copies of `e`. -/
  mul : e ≫ e ⟶ e
  /-- The comultiplication expands `e` to `e ≫ e`. -/
  comul : e ⟶ e ≫ e
  /-- Multiplication is associative up to the ambient associator. -/
  assoc : mul ▷ e ≫ mul = (α_ e e e).hom ≫ e ◁ mul ≫ mul
  /-- Comultiplication preserves the regular left action. -/
  left_linear : mul ≫ comul = e ◁ comul ≫ (α_ e e e).inv ≫ mul ▷ e
  /-- Comultiplication preserves the regular right action. -/
  right_linear : mul ≫ comul = comul ▷ e ≫ (α_ e e e).hom ≫ e ◁ mul
  /-- Comultiplication is a section of multiplication. -/
  special : comul ≫ mul = 𝟙 e

attribute [reassoc] CondensationMonad.assoc CondensationMonad.left_linear
  CondensationMonad.right_linear
attribute [reassoc (attr := simp)] CondensationMonad.special

namespace CondensationMonad
variable (m : CondensationMonad e)

/-- The underlying 1-morphism `e` is a retract of its square `e ≫ e`. -/
def retract : Retract e (e ≫ e) := ⟨m.comul, m.mul, m.special⟩

/-- The Frobenius comultiplication satisfies `(1 ⊗ δ)δ = (δ ⊗ 1)δ`
after reassociation. -/
@[reassoc] theorem coassoc :
    m.comul ≫ e ◁ m.comul = m.comul ≫ m.comul ▷ e ≫ (α_ e e e).hom := by
  have : Epi m.mul := by
    constructor
    intro Z f g h
    simpa only [← Category.assoc, m.special, Category.id_comp] using congrArg (m.comul ≫ ·) h
  exact coassoc_of_frobenius (C := EndMonoidal X) (A := e) m.mul m.comul
    m.left_linear m.right_linear

/-- The endomorphism `mul ≫ comul` of `e ≫ e` is an ordinary idempotent
in the Hom-category, split by `e`. -/
@[reassoc (attr := simp)] theorem projector_idempotent :
    (m.mul ≫ m.comul) ≫ m.mul ≫ m.comul = m.mul ≫ m.comul := by simp

end CondensationMonad

/-- A 2-condensation from `X` onto `Y` writes the identity of `Y`
as a retract of a composite through `X`. -/
structure Condensation (X Y : B) where
  /-- The forward 1-morphism `X ⟶ Y`. -/
  f : X ⟶ Y
  /-- The return 1-morphism `Y ⟶ X`. -/
  g : Y ⟶ X
  /-- The two cells `𝟙 Y ⟶ g ≫ f ⟶ 𝟙 Y` compose to the identity. -/
  retraction : Retract (𝟙 Y) (g ≫ f)

namespace Condensation

/-- The identity condensation at an object. -/
def refl (X : B) : Condensation X X :=
  ⟨𝟙 X, 𝟙 X, Retract.ofIso (λ_ (𝟙 X)).symm⟩

variable (c : Condensation X Y)

/-- Contract the middle pair by the projection `g ≫ f ⟶ 𝟙 Y`. -/
def mul : (c.f ≫ c.g) ≫ c.f ≫ c.g ⟶ c.f ≫ c.g :=
  𝟙 _ ⊗≫ c.f ◁ c.retraction.r ▷ c.g ⊗≫ 𝟙 _

/-- Insert a middle pair by the inclusion `𝟙 Y ⟶ g ≫ f`. -/
def comul : c.f ≫ c.g ⟶ (c.f ≫ c.g) ≫ c.f ≫ c.g :=
  𝟙 _ ⊗≫ c.f ◁ c.retraction.i ▷ c.g ⊗≫ 𝟙 _

end Condensation

/-- A splitting of `m` is a 2-condensation and an isomorphism
`f ≫ g ≅ e` identifying both the multiplication and comultiplication. -/
structure CondensationMonad.Splitting (m : CondensationMonad e) where
  /-- The object onto which `X` condenses. -/
  target : B
  /-- The retraction of `𝟙 target` through `X`. -/
  condensation : Condensation X target
  /-- The return composite realizes the given endomorphism. -/
  iso : condensation.f ≫ condensation.g ≅ e
  /-- The multiplication corresponds to contracting the middle pair. -/
  mul : condensation.mul ≫ iso.hom =
    iso.hom ▷ (condensation.f ≫ condensation.g) ≫ e ◁ iso.hom ≫ m.mul
  /-- The comultiplication corresponds to inserting the middle pair. -/
  comul : condensation.comul ≫ iso.hom ▷ (condensation.f ≫ condensation.g) ≫ e ◁ iso.hom =
    iso.hom ≫ m.comul

/-- Every 2-condensation monad, including nonunital ones, admits a splitting.
Local idempotent completeness and object sums are separate conditions. -/
def IsCondensationComplete (B : Type u) [Bicategory.{w,v} B] : Prop :=
  ∀ {X : B} {e : X ⟶ X} (m : CondensationMonad e), Nonempty m.Splitting

end CatLib.TwoCategory
