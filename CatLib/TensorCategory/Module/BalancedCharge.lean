/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.OuterContractions

/-! # Moving a left action through a balanced pairing

The middle balancing turns a comparison of the two actions on the first
factor into a colineator on the second. The construction respects maps
of acting objects and their tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.OuterActions
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {C M N L : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [Category* L]
    [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleCategory C C M]
    [MonoidalLeftAction C N] [MonoidalRightAction C N] [BimoduleCategory C C N]
    [MonoidalLeftAction C L] [MonoidalRightAction C L] [BimoduleCategory C C L]
    {T : BalancedBifunctor C M N L} (l : T.OuterActions C C)
    {X Y : C} {m : M} (n : N)
local notation "F" => T.first n

/-- Move the acting object to the second argument. -/
def carry (f : X ⊙ₗ m ⟶ m ⊙ᵣ X) :
    X ⊙ₗ T.toFunctor.obj (m,n) ⟶ T.toFunctor.obj (m,X ⊙ₗ n) :=
  (l.leftIso X m n).hom ≫ (F).map f ≫ (T.balance m X n).hom

theorem carry_map (a : X ⟶ Y) (f : X ⊙ₗ m ⟶ m ⊙ᵣ X) (g : Y ⊙ₗ m ⟶ m ⊙ᵣ Y)
    (w : a ⊵ₗ m ≫ g = f ≫ m ⊴ᵣ a) :
    a ⊵ₗ T.toFunctor.obj (m,n) ≫ l.carry n g =
      l.carry n f ≫ (T.second m).map (a ⊵ₗ n) := by
  let := l.leftLinear n
  have h : (F).map (m ⊴ᵣ a) ≫ (T.balance m Y n).hom =
      (T.balance m X n).hom ≫ (T.second m).map (a ⊵ₗ n) := by
    simpa [first,second] using T.naturality (𝟙 m) a (𝟙 n)
  simp only [carry,Category.assoc]
  erw [μₗ_naturality_left_assoc (F) a m,← (F).map_comp_assoc,w,(F).map_comp,Category.assoc,h]
  rfl

theorem carry_tensor (f : X ⊙ₗ m ⟶ m ⊙ᵣ X) (g : Y ⊙ₗ m ⟶ m ⊙ᵣ Y)
    (r : (X ⊗ Y) ⊙ₗ m ⟶ m ⊙ᵣ (X ⊗ Y))
    (w : r ≫ (αᵣ m X Y).hom = (αₗ X Y m).hom ≫ X ⊴ₗ g ≫
      μₗ (MonoidalRightAction.actionRight M Y) X m ≫ f ⊵ᵣ Y) :
    (αₗ X Y (T.toFunctor.obj (m,n))).hom ≫ X ⊴ₗ l.carry n g ≫ l.carry (Y ⊙ₗ n) f =
      l.carry n r ≫ (T.second m).map (αₗ X Y n).hom := by
  let := l.leftLinear n
  have h : r = (αₗ X Y m).hom ≫ X ⊴ₗ g ≫ μₗ (MonoidalRightAction.actionRight M Y) X m ≫
      f ⊵ᵣ Y ≫ (αᵣ m X Y).inv := by
    rw [← Category.assoc,← Category.assoc,← Category.assoc,Iso.eq_comp_inv,Category.assoc,Category.assoc,w]
  simp only [carry,actionHomRight_comp,Category.assoc]
  erw [← reassoc_of% l.balance_left X m Y n,μₗ_naturality_right_assoc (F) X g,
    ← μₗ_associativity_assoc (F) X Y m,T.balance_first_assoc,T.balance_tensor]
  rw [h]
  simp only [Functor.map_comp, Category.assoc]
  rfl

end CatLib.BalancedBifunctor.OuterActions
