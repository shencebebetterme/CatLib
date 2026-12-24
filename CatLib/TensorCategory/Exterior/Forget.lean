/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:59:53 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Restriction
public import CatLib.TensorCategory.Exterior.Pair
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The forgetful functor for a braided tensor product of algebras

The restriction along the second factor recovers the original
`B`-module. This identifies the forgetful functor in FGS §3.2 on
the nose on carriers and maps.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] {M N : LeftActionModules C B} {X Y Z : C}
attribute [local instance] action
variable (A B)

/-- The algebra map `B → A ⊗ B`. -/
def second : Mon.mk B ⟶ Mon.mk (A ⊗ B) :=
  (λ_ (Mon.mk B)).inv ≫ (default : Mon.trivial C ⟶ Mon.mk A) ▷ Mon.mk B

theorem second_hom : (second A B).hom = (λ_ B).inv ≫ η[A] ▷ B := rfl

/-- Forget the first algebra by restriction. -/
def forget : LeftActionModules C (A ⊗ B) ⥤ LeftActionModules C B :=
  restrictScalars (second A B).hom

theorem forget_obj (P : LeftActionModules C (A ⊗ B)) :
    ((forget A B).obj P).A = P.A := rfl

theorem forget_action (P : LeftActionModules C (A ⊗ B)) :
    ((forget A B).obj P).a = ((λ_ B).inv ≫ η[A] ▷ B) ▷ P.A ≫ P.a := rfl

theorem forget_map {P Q : LeftActionModules C (A ⊗ B)} (f : P ⟶ Q) :
    ((forget A B).map f).f = f.f := rfl

omit [BraidedCategory C] [MonObj B] in
private theorem unit_restrict (p : B ⊗ X ⟶ X) (q : A ⊗ X ⟶ X)
    (e : ((λ_ X).inv ≫ η[A] ▷ X) ≫ q = 𝟙 X) :
    ((λ_ B).inv ≫ η[A] ▷ B) ▷ X ≫ (α_ A B X).hom ≫ A ◁ p ≫ q = p := by
  calc
    _ = p ≫ ((λ_ X).inv ≫ η[A] ▷ X) ≫ q := by
      rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
      monoidal
    _ = p := by rw [e, comp_id]

theorem forget_pair_action (M : LeftActionModules (LeftActionModules C B) A) :
    ((forget A B).obj ((pair A B).obj M)).a = M.A.a := by
  rw [forget_action, pair_action]
  exact unit_restrict A B M.A.a M.a.f (congrArg Monad.Algebra.Hom.f M.unit)

def forgetPair : pair A B ⋙ forget A B ≅
    (leftActionMonad (LeftActionModules C B) A).forget :=
  NatIso.ofComponents (fun M => Monad.Algebra.isoMk (Iso.refl M.A.A) (by
    change (leftActionMonad C B).map (𝟙 M.A.A) ≫ M.A.a =
      ((forget A B).obj ((pair A B).obj M)).a ≫ 𝟙 M.A.A
    rw [forget_pair_action, CategoryTheory.Functor.map_id, id_comp]
    exact (comp_id M.A.a).symm)) (by
      intro M N f
      apply Monad.Algebra.Hom.ext
      exact (comp_id f.f.f).trans (id_comp f.f.f).symm)

end LeftActionModules.Braided

end CatLib
