/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:03:39 +08:00
-/
module

public import CatLib.TensorCategory.Extension.ModuleSchur
public import CatLib.TensorCategory.Extension.Corrections

/-! # Scalarity of pentagons lifted to module functors

For a fixed quadruple of degrees one works on a common module category,
typically the fourfold relative Deligne product of the components. Each
bracketing defines a module functor out of this category, and the five
edges are module-natural isomorphisms. Fully faithful multiplication
and indecomposability force the two composites to have scalar ratio.
No equality of these composites is part of the data.

The evaluation isomorphisms let the module functors be realized in any
presentation of the common source category.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction
namespace CatLib
set_option backward.isDefEq.respectTransparency false
universe u v

variable (k : Type*) [Field k] (B : Type*) [Category* B] [MonoidalCategory B]
  (C : Type*) [Category* C] [Preadditive C] [Linear k C] [MonoidalLeftAction B C]

/-- Five module functors and five edges of the reassociation pentagon. The
source functor is fully faithful, as for an iterated balanced tensor equivalence
followed by inclusion of the product component. -/
structure ModulePentagon where
  /-- A common source for the five bracketings. -/
  M : Type u
  [category : Category.{v} M]
  [abelian : Abelian M]
  [linear : Linear k M]
  [action : MonoidalLeftAction B M]
  [action_linear (X : B) : (actionLeft M X).Linear k]
  [locallyFinite : LocallyFinite k M]
  [nonzero : Nonempty (SimpleClass M)]
  indecomposable : IsIndecomposableSemisimpleAction (C := B) (M := M)
  semisimple : ∀ m : M, IsFiniteSemisimple m
  /-- `(((W X) Y) Z)`. -/
  source : ModuleFunctor B M C
  [full : source.toFunctor.Full]
  [faithful : source.toFunctor.Faithful]
  [source_linear : source.toFunctor.Linear k]
  /-- `((W (X Y)) Z)`. -/
  lowerLeft : ModuleFunctor B M C
  /-- `(W ((X Y) Z))`. -/
  lowerRight : ModuleFunctor B M C
  /-- `((W X) (Y Z))`. -/
  upper : ModuleFunctor B M C
  /-- `(W (X (Y Z)))`. -/
  target : ModuleFunctor B M C
  first : source ≅ lowerLeft
  middle : lowerLeft ≅ lowerRight
  last : lowerRight ≅ target
  shortLeft : source ≅ upper
  shortRight : upper ≅ target

namespace ModulePentagon
variable {k B C} (P : ModulePentagon k B C)

attribute [instance] category abelian linear action action_linear locallyFinite nonzero
  full faithful source_linear

/-- The three-edge composite in the category of module functors. -/
def longPath : P.source ≅ P.target := P.first ≪≫ P.middle ≪≫ P.last

/-- The two-edge composite in the category of module functors. -/
def shortPath : P.source ≅ P.target := P.shortLeft ≪≫ P.shortRight

/-- Module Schur's lemma gives one scalar ratio valid on the entire source. -/
theorem ratio [IsAlgClosed k] :
    ∃ r : kˣ, ∀ m, P.longPath.hom.hom.app m = r • P.shortPath.hom.hom.app m :=
  ModuleFunctor.iso_ratio_scalar k P.indecomposable P.semisimple P.longPath P.shortPath

variable (A : TensorReassociation C)
local infixr:70 " ⋆ " => A.tensor

/-- A point in the common source which evaluates to a given four-tuple.
The five commuting squares compare its edges with the five individual
associators on `W,X,Y,Z`. -/
structure Evaluation (W X Y Z : C) where
  point : P.M
  e₀ : (((W ⋆ X) ⋆ Y) ⋆ Z) ≅ P.source.toFunctor.obj point
  e₁ : ((W ⋆ (X ⋆ Y)) ⋆ Z) ≅ P.lowerLeft.toFunctor.obj point
  e₂ : (W ⋆ ((X ⋆ Y) ⋆ Z)) ≅ P.lowerRight.toFunctor.obj point
  e₃ : ((W ⋆ X) ⋆ (Y ⋆ Z)) ≅ P.upper.toFunctor.obj point
  e₄ : (W ⋆ (X ⋆ (Y ⋆ Z))) ≅ P.target.toFunctor.obj point
  first : A.right (A.α W X Y) Z ≫ e₁.hom = e₀.hom ≫ P.first.hom.hom.app point
  middle : A.α W (X ⋆ Y) Z ≫ e₂.hom = e₁.hom ≫ P.middle.hom.hom.app point
  last : A.left W (A.α X Y Z) ≫ e₄.hom = e₂.hom ≫ P.last.hom.hom.app point
  shortLeft : A.α (W ⋆ X) Y Z ≫ e₃.hom = e₀.hom ≫ P.shortLeft.hom.hom.app point
  shortRight : A.α W X (Y ⋆ Z) ≫ e₄.hom = e₃.hom ≫ P.shortRight.hom.hom.app point

variable {P A}

/-- Evaluating the functorial scalar ratio gives the defect on the actual
homogeneous objects. -/
theorem Evaluation.compare {W X Y Z : C} (e : P.Evaluation A W X Y Z) {r : kˣ}
    (h : P.longPath.hom.hom.app e.point = r • P.shortPath.hom.hom.app e.point) :
    A.right (A.α W X Y) Z ≫ A.α W (X ⋆ Y) Z ≫ A.left W (A.α X Y Z) =
      r • (A.α (W ⋆ X) Y Z ≫ A.α W X (Y ⋆ Z)) := by
  apply (cancel_mono e.e₄.hom).mp
  rw [Linear.units_smul_comp, Category.assoc, Category.assoc, e.last, ← Category.assoc (A.α _ _ _),
    e.middle, Category.assoc, ← Category.assoc, e.first, Category.assoc, Category.assoc (A.α _ _ _),
    e.shortRight, ← Category.assoc (A.α _ _ _), e.shortLeft, Category.assoc, ← Linear.comp_units_smul]
  exact congrArg (e.e₀.hom ≫ ·) h

end ModulePentagon

namespace TensorReassociation.GradedStructure
variable {k C} {G : Type*} [Group G] {A : TensorReassociation C} (D : A.GradedStructure k G)

/-- A common module-functor pentagon in each ordered quadruple of degrees,
with evaluation at all four-tuples of homogeneous objects. -/
structure ModulePresentation where
  face : G → G → G → G → ModulePentagon.{u,v} k B C
  evaluate (W X Y Z : C) :
    (face (D.grade W) (D.grade X) (D.grade Y) (D.grade Z)).Evaluation A W X Y Z

variable {B D} [IsAlgClosed k]

/-- When the five edges lift to module-natural isomorphisms, their scalar
pentagon defect exists. No scalar or cocycle is supplied by the presentation. -/
theorem ModulePresentation.exists_defect (P : D.ModulePresentation B) :
    ∃ ω, D.HasDefect ω := by
  choose ω h using fun a b c d => (P.face a b c d).ratio
  exact ⟨ω, fun W X Y Z => (P.evaluate W X Y Z).compare (h _ _ _ _ _)⟩

end TensorReassociation.GradedStructure
end CatLib
