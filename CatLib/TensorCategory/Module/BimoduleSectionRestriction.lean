/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:02:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.LineatorRestriction
public import CatLib.TensorCategory.Module.BimoduleCrossing
public import CatLib.TensorCategory.Module.BimoduleInverse
public import CatLib.CategoryTheory.Monoidal.PairPresentationSections

/-! # Bimodule restriction of a module functor for a joint action

A monoidal presentation of a bimodule action on pairs identifies the
ordered product with the simultaneous action. Reversing the order inserts
the bimodule interchange. Both formulas are necessary to transport the
mixed coherence of a module functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.LineatorRestriction
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3900

variable {C D M N E : Type*} [Category* C] [Category* D] [Category* M] [Category* N] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalRightAction D M]
    [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]
    [MonoidalLeftAction E M] [MonoidalLeftAction E N]
    (J : C × Dᴹᵒᵖ ⥤ E) [J.Monoidal]
    (q : PairInterchange.Presentation (BimoduleCategory.pairInterchange C D M)
      (J ⋙ curriedActionMop E M))
    (r : PairInterchange.Presentation (BimoduleCategory.pairInterchange C D N)
      (J ⋙ curriedActionMop E N))

local notation "L" => Prod.sectL C (𝟙_ Dᴹᵒᵖ)
local notation "R" => Prod.sectR (𝟙_ C) Dᴹᵒᵖ

theorem mixed (H : M ⥤ N) [H.LeftLinear E] (X : C) (Y : Dᴹᵒᵖ) :
    Square (pair (restricted H J (L) q.leftIso r.leftIso X)
        (restricted H J (R) q.rightIso r.rightIso Y))
      (pair (restricted H J (R) q.rightIso r.rightIso Y)
        (restricted H J (L) q.leftIso r.leftIso X))
      ((BimoduleCategory.pairInterchange C D M).swap X Y).hom
      ((BimoduleCategory.pairInterchange C D N).swap X Y).hom := by
  have h := join H J (X := (𝟙_ C,Y)) (Y := (X,𝟙_ Dᴹᵒᵖ))
    ((λ_ X).hom ×ₘ (ρ_ Y).hom) (q.rightIso.app Y) (r.rightIso.app Y)
    (q.leftIso.app X) (r.leftIso.app X)
  have l := join H J (X := (X,𝟙_ Dᴹᵒᵖ)) (Y := (𝟙_ C,Y))
    ((ρ_ X).hom ×ₘ (λ_ Y).hom) (q.leftIso.app X) (r.leftIso.app X)
    (q.rightIso.app Y) (r.rightIso.app Y)
  simp only [Iso.app_hom, q.ordered, r.ordered] at h
  simp only [Iso.app_hom, q.reversed, r.reversed] at l
  exact h.cancel l

/-- Restricting an enveloping module functor to each unit section. -/
def bimodule (H : ModuleFunctor E M N) : BimoduleFunctor C D M N where
  toModuleFunctor := restrict H.toFunctor J (L) q.leftIso r.leftIso
  rightLinear := (restrict H.toFunctor J (R) q.rightIso r.rightIso).linear
  interchange X m Y := by
    have h := mixed J q r H.toFunctor X (mop Y) m
    change _ ≫ _ ≫ _ = (_ ≫ _) ≫ _ at h
    rw [assoc] at h
    exact h

/-- The underlying equivalence is unchanged by bimodule restriction. -/
def bimoduleEquivalence (H : ModuleEquivalence E M N) : BimoduleCategoryEquivalence C D M N := by
  let T := bimodule J q r H.toModuleFunctor
  letI : T.toFunctor.IsEquivalence := inferInstanceAs H.toFunctor.IsEquivalence
  exact T.asEquivalence

end CatLib.LineatorRestriction
