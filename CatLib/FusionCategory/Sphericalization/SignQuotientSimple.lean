/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:12:35 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignQuotient
public import CatLib.FusionCategory.Sphericalization.NegativeFiber

/-! # Simple objects of the quotient by a negative boson

The change of pivotal dimension under the sign rules out fixed simples.
By free-forgetful adjunction, the free modules on simples are simple,
and two of them are isomorphic exactly on the same sign orbit. Every
simple module occurs in this way.
-/

@[expose] public section
noncomputable section
namespace CatLib.SignQuotient

open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {T : Type 1} [Category.{0} T] [FusionCategory ℂ T]
variable (p : PivotalStructure T) (b : Center T) (e : b ⊗ b ≅ 𝟙_ (Center T))
  (self : (β_ b b).hom = 𝟙 _) (neg : pivotalDimension ℂ p b.1 = -1)

local notation "M" => Modules p b e self neg
local notation "F" => free p b e self neg
local notation "a" => adjunction p b e self neg
local notation "w" => Functor.mapIso (Center.forget T) e
local notation "s" => freeIso p b e self neg

/-- Free induction preserves simplicity. -/
theorem simple (X : T) [Simple X] : Simple ((F).obj X) :=
  NegativeFiber.simple (a) p b.1 neg (w) (s) X

/-- Induction identifies precisely the two simples in a sign orbit. -/
theorem iso_iff (X Y : T) [Simple X] [Simple Y] :
    Nonempty ((F).obj X ≅ (F).obj Y) ↔ Nonempty (X ≅ Y) ∨ Nonempty (X ≅ Y ⊗ b.1) :=
  NegativeFiber.iso_iff (a) p b.1 neg (w) (s) X Y

/-- The sign becomes the unit in the central quotient. -/
def signIso : (F).obj b.1 ≅ 𝟙_ M :=
  NegativeFiber.signIso (a) p b.1 neg (w) (s)

/-- Every simple of the quotient is induced by a simple of the base. -/
theorem surjective (Y : M) [Simple Y] :
    ∃ X : T, Simple X ∧ Nonempty ((F).obj X ≅ Y) :=
  NegativeFiber.surjective (a) p b.1 neg (w) (s) Y

/-- The rank of a negative sign quotient is half the original rank. -/
theorem rank : Nat.card (SimpleClass T) = 2 * Nat.card (SimpleClass M) :=
  NegativeFiber.rank (a) p b.1 neg (w) (s)

end CatLib.SignQuotient
