/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:11:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Inclusion

/-! # Cross quotients invert cross products -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open CategoryTheory.Adjunction
variable (T : Monad C) (Q : Monad T.Algebra)
local notation "J" => Monad.comparison (T.adj.comp Q.adj)

variable {T} {P : Monad C} (f : T ⟶ P)
    {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ Monad.algebraFunctorOfMonadHom f)

/-- Proposition 4.11(a) for any choice of left adjoint. -/
def productQuotient : product T a.toMonad ≅ P := by
  have := monadic f a
  let i : P.forget ≅ Monad.comparison a ⋙ a.toMonad.forget ⋙ T.forget := Iso.refl _
  exact asIso (monadMap P.adj (T.adj.comp a.toMonad.adj) (Monad.comparison a) i) ≪≫
    adjToMonadIso P

variable (T)
variable [(Monad.comparison (T.adj.comp Q.adj)).IsEquivalence]
    {G : T.Algebra ⥤ (product T Q).Algebra}
    (b : G ⊣ Monad.algebraFunctorOfMonadHom (inclusion T Q))

/-- Proposition 4.11(b) for any choice of left adjoint. -/
def quotientProduct : b.toMonad ≅ Q :=
  asIso (monadMap Q.adj b (J) (restrictIso T Q)) ≪≫ adjToMonadIso Q

def quotient (f : T ⟶ P) (h : HasPairs f) : Monad T.Algebra := (adj f h).toMonad

def product_inverse : quotient T (inclusion T Q) (product_pairs T Q) ≅ Q :=
  quotientProduct T Q _

def quotient_inverse (h : HasPairs f) : product T (quotient T f h) ≅ P :=
  productQuotient f (adj f h)

end CatLib.Bimonad.Cross
