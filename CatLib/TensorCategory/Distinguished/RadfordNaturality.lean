/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:33:17 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordComparison

/-! # Naturality of the twisted double duals (EGNO 7.19.1)

A morphism of the two consecutive duality pairings moves through the
projective pairing. We use the same lemma for a change of duality data
and for the naturality of the Radford comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
  {D : C}

namespace Pairing
variable (t : Pairing k D)
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual

section
variable {X Y P : C} [Projective P] {L M U W : C}
  [ExactPairing L X] [ExactPairing U L] [ExactPairing M Y] [ExactPairing W M]

/-- Slide a double mate through the left-hand pairing. -/
theorem leftForm_map (f : X ⟶ Y) (b : M ⟶ L) (c : U ⟶ W)
    (cup : η_ M Y ≫ b ▷ Y = η_ L X ≫ L ◁ f)
    (cap : M ◁ c ≫ ε_ W M = b ▷ U ≫ ε_ U L)
    (g : P ⟶ U ⊗ D) (a : Y ⟶ P) :
    t.leftForm Y M W P (g ≫ c ▷ D) a = t.leftForm X L U P g (f ≫ a) := by
  have := projective_tensor_left L P
  have := projective_tensor_left M P
  have mate : (tensorLeftHomEquiv P W M D).symm (g ≫ c ▷ D) =
      b ▷ P ≫ (tensorLeftHomEquiv P U L D).symm g := by
    dsimp [tensorLeftHomEquiv]
    rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, cap, comp_whiskerRight, Category.assoc,
      ← whisker_exchange_assoc b, associator_inv_naturality_left_assoc]
  rw [leftForm_apply, leftForm_apply, mate, t.natural, Category.assoc, whisker_exchange,
    ← Category.assoc, cup, Category.assoc, whiskerLeft_comp]

end

section
variable {X Y P : C} [Projective P] {R S V W : C}
  [ExactPairing X R] [ExactPairing R V] [ExactPairing Y S] [ExactPairing S W]

/-- Slide a double mate through the right-hand pairing. -/
theorem rightForm_map (f : X ⟶ Y) (b : S ⟶ R) (c : V ⟶ W)
    (cup : η_ Y S ≫ Y ◁ b = η_ X R ≫ f ▷ R)
    (cap : c ▷ S ≫ ε_ S W = V ◁ b ≫ ε_ R V)
    (g : P ⟶ D ⊗ V) (a : Y ⟶ P) :
    t.rightForm Y S W P (g ≫ D ◁ c) a = t.rightForm X R V P g (f ≫ a) := by
  have := projective_tensor_right P R
  have := projective_tensor_right P S
  have mate : (tensorRightHomEquiv P S W D).symm (g ≫ D ◁ c) =
      P ◁ b ≫ (tensorRightHomEquiv P R V D).symm g := by
    dsimp [tensorRightHomEquiv]
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, cap, whiskerLeft_comp, Category.assoc,
      whisker_exchange_assoc g b, associator_naturality_right_assoc]
  rw [rightForm_apply, rightForm_apply, mate, t.natural, Category.assoc, ← whisker_exchange,
    ← Category.assoc, cup, Category.assoc, comp_whiskerRight]

end

/-- The comparison intertwines any map and its double mates. In particular
this controls changes from tensor product pairings to chosen pairings. -/
theorem crossing_map {X Y L M R S U W V Z : C}
    [ExactPairing L X] [ExactPairing X R] [ExactPairing U L] [ExactPairing R V]
    [ExactPairing M Y] [ExactPairing Y S] [ExactPairing W M] [ExactPairing S Z]
    (f : X ⟶ Y) (l : M ⟶ L) (r : S ⟶ R) (u : U ⟶ W) (v : V ⟶ Z)
    (lc : η_ M Y ≫ l ▷ Y = η_ L X ≫ L ◁ f)
    (le : M ◁ u ≫ ε_ W M = l ▷ U ≫ ε_ U L)
    (rc : η_ Y S ≫ Y ◁ r = η_ X R ≫ f ▷ R)
    (re : v ▷ S ≫ ε_ S Z = V ◁ r ≫ ε_ R V) :
    u ▷ D ≫ (t.crossing Y M S W Z).hom =
      (t.crossing X L R U V).hom ≫ D ◁ v := by
  apply (cancel_epi (Projective.π (U ⊗ D))).mp
  apply (t.rightForm Y S Z _).injective
  ext a
  rw [← Category.assoc, ← Category.assoc _ (t.crossing X L R U V).hom,
    crossing_eq, t.leftForm_map f l u lc le, t.rightForm_map f r v rc re, crossing_eq]

/-- Naturality in every object, including nonsplit extensions. -/
theorem component_natural {X Y : C} (f : X ⟶ Y) :
    (doubleLeftDual C).map f ▷ D ≫ (t.component Y).hom =
      (t.component X).hom ≫ D ◁ (doubleDual C).map f :=
  t.crossing_map f (ᘁf) (fᘁ) (ᘁ(ᘁf)) ((fᘁ)ᘁ)
    (coevaluation_comp_leftAdjointMate f) (leftAdjointMate_comp_evaluation (ᘁf))
    (coevaluation_comp_rightAdjointMate f) (rightAdjointMate_comp_evaluation (fᘁ))

end Pairing
end CatLib.Radford
