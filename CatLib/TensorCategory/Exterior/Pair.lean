/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:58:50 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Composite
public import CatLib.TensorCategory.Exterior.InternalModules
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Modules over a braided tensor product from two compatible actions

Apply the comparison of the composite adjunction and restrict along
the monad isomorphism. Its action on an exterior pair is equation (28)
of Faitg, Gainutdinov and Schweigert.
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
local notation "T" => leftActionMonad C (A ⊗ B)
local notation "S" => leftActionMonad C B
local notation "R" => leftActionMonad (LeftActionModules C B) A
local notation "j" => Adjunction.comp (Monad.adj S) (Monad.adj R)

/-- Combine a `B`-module and a `B`-linear `A`-action on it. -/
def pair : LeftActionModules (LeftActionModules C B) A ⥤ LeftActionModules C (A ⊗ B) :=
  Monad.comparison (j) ⋙ (Monad.algebraEquivOfIsoMonads (monadIso A B)).inverse

theorem pair_obj (M : LeftActionModules (LeftActionModules C B) A) :
    ((pair A B).obj M).A = M.A.A := rfl

theorem pair_action (M : LeftActionModules (LeftActionModules C B) A) :
    ((pair A B).obj M).a = (α_ A B M.A.A).hom ≫ A ◁ M.A.a ≫ M.a.f :=
  congrArg ((α_ A B M.A.A).hom ≫ ·) (composite_counit A B M)

theorem pair_map {P Q : LeftActionModules (LeftActionModules C B) A} (f : P ⟶ Q) :
    ((pair A B).map f).f = f.f.f := rfl

/-- The exterior bifunctor in the braided tensor product algebra. -/
def product : LeftActionModules C A × LeftActionModules C B ⥤ LeftActionModules C (A ⊗ B) :=
  exterior A ⋙ pair A B

variable {A B}
open scoped CategoryTheory.Prod

theorem product_obj (L : LeftActionModules C A) (M : LeftActionModules C B) :
    ((product A B).obj (L,M)).A = L.A ⊗ M.A := rfl

theorem product_map {L K : LeftActionModules C A} (f : L ⟶ K) (g : M ⟶ N) :
    ((product A B).map (f ×ₘ g)).f = f.f ⊗ₘ g.f :=
  (MonoidalCategory.tensorHom_def f.f g.f).symm

/-- The action on the exterior product is FGS (28). -/
theorem product_action (L : LeftActionModules C A) (M : LeftActionModules C B) :
    ((product A B).obj (L,M)).a = tensorμ A B L.A M.A ≫ (L.a ⊗ₘ M.a) := by
  change ((pair A B).obj ((exteriorAt A M).obj L)).a = _
  rw [pair_action]
  change (α_ A B (L.A ⊗ M.A)).hom ≫ A ◁ ((translate B L.A).obj M).a ≫
    (α_ A L.A M.A).inv ≫ L.a ▷ M.A = _
  rw [translate_action, tensorμ, MonoidalCategory.tensorHom_def']
  monoidal

end LeftActionModules.Braided

end CatLib
