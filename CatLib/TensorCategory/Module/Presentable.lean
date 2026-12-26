/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Linear.LocallyPresentable
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

@[expose] public section
universe w v u

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction MonoidalRightAction

/-- An *`A`-`B`-bimodule action* on a category `M`, for monoidal categories `A` and `B`, with no
linearity or presentability: a left `A`-action and a right `B`-action (Mathlib's
`MonoidalLeftAction`, `MonoidalRightAction`) with a middle associativity isomorphism
`(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)`, natural in `a`, `m`, `b`, satisfying the two pentagons (against
`αₗ` and `αᵣ`) and the two triangles (against `λₗ` and `ρᵣ`).
Regime: `A`, `B`, `M` are any categories, each in its own pair of universes, `A` and `B`
monoidal. The class carries the data `middleAssoc`; it is not a `Prop`. EGNO 7.1.7 lists the two
pentagons only. The two triangles are the "two additional triangle axioms" of DSPS 2.2.6; they
follow from the pentagons and naturality by Kelly's argument for the unit, so the class has the
same structures as EGNO's definition.
Not claimed: linearity, cocontinuity or presentability of the actions (`Pr.BimoduleCategory`), or
the identification with left module categories over `A × Bᴹᵒᵖ`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.1.7.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.6.
Catalogue: qt-def-bimodule-category-2. -/
class BimoduleAction (A B M : Type*) [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] [Category M] [MonoidalLeftAction A M] [MonoidalRightAction B M] where
  /-- The middle associativity isomorphism `(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)`. -/
  middleAssoc (a : A) (m : M) (b : B) : (a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)
  middleAssoc_naturality_left {a a' : A} (f : a ⟶ a') (m : M) (b : B) :
    (f ⊵ₗ m) ⊵ᵣ b ≫ (middleAssoc a' m b).hom = (middleAssoc a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b)
  middleAssoc_naturality_mid (a : A) {m m' : M} (g : m ⟶ m') (b : B) :
    (a ⊴ₗ g) ⊵ᵣ b ≫ (middleAssoc a m' b).hom = (middleAssoc a m b).hom ≫ a ⊴ₗ (g ⊵ᵣ b)
  middleAssoc_naturality_right (a : A) (m : M) {b b' : B} (h : b ⟶ b') :
    (a ⊙ₗ m) ⊴ᵣ h ≫ (middleAssoc a m b').hom = (middleAssoc a m b).hom ≫ a ⊴ₗ (m ⊴ᵣ h)
  pentagon_left (a a' : A) (m : M) (b : B) :
    (middleAssoc (a ⊗ a') m b).hom ≫ (αₗ a a' (m ⊙ᵣ b)).hom =
      (αₗ a a' m).hom ⊵ᵣ b ≫ (middleAssoc a (a' ⊙ₗ m) b).hom ≫ a ⊴ₗ (middleAssoc a' m b).hom
  pentagon_right (a : A) (m : M) (b b' : B) :
    (middleAssoc a m (b ⊗ b')).hom ≫ a ⊴ₗ (αᵣ m b b').hom =
      (αᵣ (a ⊙ₗ m) b b').hom ≫ (middleAssoc a m b).hom ⊵ᵣ b' ≫ (middleAssoc a (m ⊙ᵣ b) b').hom
  triangle_left (m : M) (b : B) :
    (middleAssoc (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom = (λₗ m).hom ⊵ᵣ b
  triangle_right (a : A) (m : M) :
    (middleAssoc a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom = (ρᵣ (a ⊙ₗ m)).hom

end CategoryTheory.MonoidalCategory
