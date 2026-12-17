/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:37:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.TwoCategory.TwoVect.Module.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braided left modules and local right modules

Davydov and Nikshych, [*Braided Picard groups*](https://arxiv.org/abs/2006.08022),
Definition 4.1, use a left module. Décoppet and Xu,
[*Local Modules in Braided Monoidal 2-Categories*](https://arxiv.org/abs/2307.02843),
Definition 3.1.1 and Proposition 3.1.3, use a right module and then
pass to its induced left module by the inverse braiding.

We take the left action as input. We construct the corresponding right
action, with `m ⊙ᵣ X = X ⊙ₗ m`, and prove the equivalence of the two
systems of coherence diagrams for natural automorphisms of the action.
The proof allows non-strict associators.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]
    [MonoidalLeftAction C M]

/-- Action evaluated on pairs in the order `(X,m)`. -/
abbrev actionPairs := Functor.uncurry.obj (curriedAction C M)

/-- The natural automorphism before imposing the two diagrams. -/
abbrev ActionIso := actionPairs C M ≅ actionPairs C M

variable [BraidedCategory C]

/-- Give the same action a right-module presentation using the inverse
braiding. Its right associator is computed by `rightAssoc_eq`. -/
@[instance_reducible] def rightPresentation : MonoidalRightAction C M :=
  letI := reverseBraiding C
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (unreversedFunctor (unmopFunctor C ⋙ curriedActionMop C M))

namespace ActionIso
variable {C M}

/-- Act with a braiding on the module object. -/
def cross (X Y : C) (m : M) : (X ⊗ Y) ⊙ₗ m ≅ (Y ⊗ X) ⊙ₗ m :=
  (actionRight C m).mapIso (β_ X Y)

/-- Décoppet–Xu orient the associator from `(m ⊙ᵣ X) ⊙ᵣ Y` to
`m ⊙ᵣ (X ⊗ Y)`, opposite to Mathlib's `αᵣ`. -/
def rightAssoc (X Y : C) (m : M) : Y ⊙ₗ (X ⊙ₗ m) ≅ (X ⊗ Y) ⊙ₗ m :=
  (αₗ Y X m).symm ≪≫ (cross X Y m).symm

theorem rightAssoc_eq (X Y : C) (m : M) :
    letI := rightPresentation C M
    (αᵣ m X Y).symm = rightAssoc X Y m := by
  let _ := rightPresentation C M
  exact Iso.ext rfl

/-- The associativity isomorphism in the induced left module recovers
the given one. This checks the orientation of the inverse braiding. -/
theorem induced_left (X Y : C) (m : M) :
    (cross Y X m).symm ≪≫ (rightAssoc Y X m).symm = αₗ X Y m := by
  simp [rightAssoc]

variable (s : ActionIso C M)

/-- Davydov–Nikshych (4.1), including the unit normalization. -/
structure BraidingLaws : Prop where
  unit (m : M) : s.app (𝟙_ C, m) = Iso.refl _
  slide (X Y : C) (m : M) :
    s.app (X, Y ⊙ₗ m) ≪≫ (αₗ X Y m).symm ≪≫ (cross Y X m).symm ≪≫ αₗ Y X m =
      (αₗ X Y m).symm ≪≫ cross X Y m ≪≫ αₗ Y X m ≪≫
        (actionLeft M Y).mapIso (s.app (X,m))
  tensor (X Y : C) (m : M) :
    s.app (X ⊗ Y,m) ≪≫ cross X Y m ≪≫ αₗ Y X m =
      (cross Y X m).symm ≪≫ αₗ Y X m ≪≫ (actionLeft M Y).mapIso (s.app (X,m)) ≪≫
        s.app (Y, X ⊙ₗ m)

/-- Décoppet–Xu (29) and (30), written in right action coordinates. -/
structure HolonomyLaws : Prop where
  unit (m : M) : s.app (𝟙_ C, m) = Iso.refl _
  product (X Y : C) (m : M) :
    (actionLeft M Y).mapIso (s.app (X,m)) ≪≫ s.app (Y, X ⊙ₗ m) ≪≫ rightAssoc X Y m =
      rightAssoc X Y m ≪≫ cross X Y m ≪≫ cross Y X m ≪≫ s.app (X ⊗ Y,m)
  exchange (X Y : C) (m : M) :
    s.app (Y, X ⊙ₗ m) ≪≫ rightAssoc X Y m ≪≫ (cross Y X m).symm ≪≫ (rightAssoc Y X m).symm =
      rightAssoc X Y m ≪≫ cross X Y m ≪≫ (rightAssoc Y X m).symm ≪≫
        (actionLeft M X).mapIso (s.app (Y,m))

/-- The two pairs of equations define exactly the same automorphisms
of the action. The product equation is obtained by moving the two
outer crossings and associators to opposite sides of (4.1). -/
theorem laws_iff : s.HolonomyLaws ↔ s.BraidingLaws := by
  constructor
  · intro h
    refine ⟨h.unit, fun X Y m => ?_, fun X Y m => ?_⟩
    · simpa [rightAssoc] using h.exchange Y X m
    · have e := congrArg (fun i =>
        (cross Y X m).symm ≪≫ αₗ Y X m ≪≫ i ≪≫ cross X Y m ≪≫ αₗ Y X m)
          (h.product X Y m).symm
      simpa [rightAssoc] using e
  · intro h
    refine ⟨h.unit, fun X Y m => ?_, fun X Y m => ?_⟩
    · have e := congrArg (fun i =>
        (αₗ Y X m).symm ≪≫ cross Y X m ≪≫ i ≪≫ rightAssoc X Y m)
          (h.tensor X Y m).symm
      simpa [rightAssoc] using e
    · simpa [rightAssoc] using h.slide Y X m

end ActionIso

/-- A left-module braiding is an automorphism of the action satisfying
the two diagrams and unit law of Davydov–Nikshych. -/
def ModuleBraiding := {s : ActionIso C M // s.BraidingLaws}

/-- Right-module holonomies and left-module braidings correspond,
with no restriction on the natural transformation beyond the stated diagrams. -/
def actionBraidingEquiv :
    {s : ActionIso C M // s.HolonomyLaws} ≃ ModuleBraiding C M :=
  (Equiv.refl (ActionIso C M)).subtypeEquiv (p := ActionIso.HolonomyLaws)
    (q := ActionIso.BraidingLaws) ActionIso.laws_iff

end CatLib.TwoCategory.TwoVect
