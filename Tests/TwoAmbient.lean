/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:04:11 +08:00
-/
import CatLib.TwoCategory.Center.Ambient

/-! # The normalized half-braiding of the scalar group center -/

noncomputable section
open CategoryTheory Bicategory
open CatLib.TwoCategory.HigherCenter

variable {G K : Type*} [Group G] [AddCommGroup K]
    {X Y : Z₁ G K} {a b c : Point G K}

example : Point G K ≃ G := Point.labels _ _
example : Nonempty (a ⟶ b) ↔ a.label = b.label := Point.hom_iff
example : Subsingleton (a ⟶ b) := inferInstance
example (f g : a ⟶ b) : (f ⟶ g) ≃ K := Point.scalars f g
example : Z₁ G K ≃ AmbientCentral G K := ambientEquiv _ _
example : ((forgetAmbient G K).mapFunctor X Y).Faithful := inferInstance

example (X : Z₁ G K) :
    Pseudofunctor.StrongTrans
      ((ambient G K).tensoringLeft (underlying X)).toPseudofunctor
      ((ambient G K).tensoringRight (underlying X)).toPseudofunctor :=
  halfBraiding X

example (X : Z₁ G K) (a b : Point G K) :
    (halfHexagon X a b).hom.app () = X.cell () () () a.label b.label := rfl

example (X : Z₁ G K) (a b c : Point G K) :
    Comparisons.splitLast (halfHexagon X) a b c =
      Comparisons.splitFirst (halfHexagon X) a b c :=
  halfHexagon_pentagon _ _ _ _

example (f : X ⟶ Y) (a : Point G K) :
    (centralSquare f a).hom.app () = f.cmp () () a.label := rfl

example (F : BimoduleEnd (MonoidHom.id G) K) :
    ((ambientEquiv G K) ((centerComparison G K).functor.obj F)).obj.label =
      F.label.obj 1 := rfl

#print axioms Point.labels
#print axioms Point.hom_iff
#print axioms Point.scalars
#print axioms Point.tensor_scalar
#print axioms halfBraiding
#print axioms halfEquivalence
#print axioms crossing_unique
#print axioms comparison_natural
#print axioms halfHexagon_pentagon
#print axioms ambientEquiv
#print axioms centralSquare_compare
#print axioms centralSquare_modification
#print axioms forgetAmbient_faithful
