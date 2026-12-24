/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:05:15 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Forget
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Restriction to the first factor of a braided algebra product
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

/-- The algebra map `A → A ⊗ B`. -/
def first : Mon.mk A ⟶ Mon.mk (A ⊗ B) :=
  (ρ_ (Mon.mk A)).inv ≫ Mon.mk A ◁ (default : Mon.trivial C ⟶ Mon.mk B)

theorem first_hom : (first A B).hom = (ρ_ A).inv ≫ A ◁ η[B] := rfl

/-- Restrict along the first inclusion. -/
def restrict : LeftActionModules C (A ⊗ B) ⥤ LeftActionModules C A :=
  restrictScalars (first A B).hom

theorem restrict_action (P : LeftActionModules C (A ⊗ B)) :
    ((restrict A B).obj P).a = ((ρ_ A).inv ≫ A ◁ η[B]) ▷ P.A ≫ P.a := rfl

omit [BraidedCategory C] [MonObj A] in
private theorem unit_first (p : B ⊗ X ⟶ X) (q : A ⊗ X ⟶ X)
    (e : ((λ_ X).inv ≫ η[B] ▷ X) ≫ p = 𝟙 X) :
    ((ρ_ A).inv ≫ A ◁ η[B]) ▷ X ≫ (α_ A B X).hom ≫ A ◁ p ≫ q = q := by
  calc
    _ = A ◁ (((λ_ X).inv ≫ η[B] ▷ X) ≫ p) ≫ q := by monoidal
    _ = q := by rw [e, whiskerLeft_id, id_comp]

theorem restrict_pair_action (M : LeftActionModules (LeftActionModules C B) A) :
    ((restrict A B).obj ((pair A B).obj M)).a = M.a.f := by
  rw [restrict_action, pair_action]
  exact unit_first A B M.A.a M.a.f M.A.unit

end LeftActionModules.Braided

end CatLib
