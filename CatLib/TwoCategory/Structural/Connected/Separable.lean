/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:25:51 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Reconstruction
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Separable algebra presentations of arbitrary condensates

A 2-condensation whose forward leg admits a right adjoint can be
replaced, at the same endpoints and with that same forward leg, by
a separable adjunction. This assertion concerns the objects reached
by condensation. It does not require the original nonunital Frobenius
multiplication to have a unit. The internal end of the chosen leg
presents the corresponding module over the base loops.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
attribute [local instance] Comparison.action
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {G X : B}

namespace Condensation
variable (c : Condensation G X) {r : X ⟶ G} (a : Bicategory.Adjunction c.f r)

/-- Mate of the projection of the given retract under `c.f ⊣ r`. -/
def toAdjoint : c.g ⟶ r := a.homEquiv₂ c.retraction.r ≫ (λ_ r).hom

/-- The projection of the original retract factors through the
counit by the mate identity. -/
theorem toAdjoint_counit : c.toAdjoint a ▷ c.f ≫ a.counit = c.retraction.r := by
  have h := (a.homEquiv₂ (g := c.g) (h := 𝟙 X)).symm_apply_apply c.retraction.r
  rw [Bicategory.Adjunction.homEquiv₂_symm_apply] at h
  refine Eq.trans ?_ h
  unfold toAdjoint
  bicategory

/-- Compose the original inclusion with the mate to split the new
counit. The forward leg remains `c.f`. -/
def separable : SeparableAdjunction c.f r where
  toAdjunction := a
  section_ := c.retraction.i ≫ c.toAdjoint a ▷ c.f
  section_counit := by rw [Category.assoc, c.toAdjoint_counit a, c.retraction.retract]

end Condensation

variable [HasAdjoints B]

/-- With adjoints, the objects of the component are exactly the
targets of separable adjunctions from its base. -/
theorem condenses_iff_separable :
    Nonempty (Condensation G X) ↔
      ∃ (f : G ⟶ X) (g : X ⟶ G), Nonempty (SeparableAdjunction f g) := by
  constructor
  · rintro ⟨c⟩
    let := HasAdjoints.isLeftAdjoint c.f
    exact ⟨c.f, _, ⟨c.separable (Bicategory.Adjunction.ofIsLeftAdjoint c.f)⟩⟩
  · rintro ⟨f,g,⟨a⟩⟩
    exact ⟨a.toCondensation⟩

namespace Condensation
variable (c : Condensation G X)

local instance leftAdjoint : Bicategory.IsLeftAdjoint c.f := HasAdjoints.isLeftAdjoint c.f

/-- The separable adjunction given by the chosen right adjoint. -/
def adjoint : SeparableAdjunction c.f (Bicategory.rightAdjoint c.f) :=
  c.separable (Bicategory.Adjunction.ofIsLeftAdjoint c.f)

/-- The monoid in loops `f ≫ fᴿ` with multiplication given by the counit. -/
def algebra : Mon (EndMonoidal G) where
  X := c.f ≫ Bicategory.rightAdjoint c.f
  mon := c.adjoint.toSeparableMonad.monad

theorem algebra_separable : IsSeparableAlgebraObject c.algebra.X :=
  c.adjoint.toSeparableMonad.isSeparable

/-- The internal endomorphisms at the forward leg recover this algebra. -/
def endIso : (c.adjoint.internalHom c.f).endAlgebra ≅ c.algebra :=
  SeparableSplitting.algebraIso (A := c.algebra) c.adjoint.splitting

variable (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B]

/-- The resulting equivalence `Hom(G,X) ≃ Mod(f ≫ fᴿ)` does not
require global completeness or an algebraically closed field. -/
def presentation :
    ModuleEquivalence (EndMonoidal G) (G ⟶ X) (RightModules c.algebra.X) :=
  SeparableSplitting.moduleEquivalence (A := c.algebra) k c.adjoint.splitting

end Condensation
end CatLib.TwoCategory
