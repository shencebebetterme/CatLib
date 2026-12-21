/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:26:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Maps
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The two equations defining a triple cotensor product -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace Cotensor
variable (S : Cotensor H)
variable (M N P : Comodule H)

def expandLeft : (S.obj M N).A ⊗ P.A ⟶ M.A ⊗ N.A ⊗ P.A :=
  S.i M N ▷ P.A ≫ (α_ _ _ _).hom

def expandRight : M.A ⊗ (S.obj N P).A ⟶ (M.A ⊗ N.A) ⊗ P.A :=
  M.A ◁ S.i N P ≫ (α_ _ _ _).inv

def leftTarget : (S.obj M N).A ⊗ H ⊗ P.A ⟶ M.A ⊗ N.A ⊗ H ⊗ P.A :=
  S.i M N ▷ (H ⊗ P.A) ≫ (α_ _ _ _).hom

def rightTarget : M.A ⊗ H ⊗ (S.obj N P).A ⟶ (M.A ⊗ H ⊗ N.A) ⊗ P.A :=
  M.A ◁ H ◁ S.i N P ≫ M.A ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv

instance : Mono (S.leftTarget M N P) := by unfold leftTarget; infer_instance
instance : Mono (S.rightTarget M N P) := by unfold rightTarget; infer_instance

theorem left_first :
    S.expandLeft M N P ≫ M.A ◁ S.r.first N P =
      S.r.first (S.obj M N) P ≫ S.leftTarget M N P := by
  unfold expandLeft first leftTarget
  symm
  rw [assoc,assoc,← associator_naturality_left_assoc,← comp_whiskerRight_assoc,S.right_co]
  monoidal

theorem left_second :
    S.expandLeft M N P ≫ M.A ◁ second N P = second (S.obj M N) P ≫ S.leftTarget M N P := by
  change S.expandLeft M N P ≫ M.A ◁ N.A ◁ co P =
    (S.obj M N).A ◁ co P ≫ S.leftTarget M N P
  rw [expandLeft,leftTarget,whisker_exchange_assoc,assoc,associator_naturality_right]

theorem right_first :
    S.expandRight M N P ≫ S.r.first M N ▷ P.A =
      S.r.first M (S.obj N P) ≫ S.rightTarget M N P := by
  unfold expandRight first rightTarget
  rw [assoc,assoc,← associator_naturality_right_assoc,← whisker_exchange_assoc]
  monoidal

theorem right_second :
    S.expandRight M N P ≫ second M N ▷ P.A =
      second M (S.obj N P) ≫ S.rightTarget M N P := by
  change S.expandRight M N P ≫ (M.A ◁ co N) ▷ P.A =
    M.A ◁ co (S.obj N P) ≫ S.rightTarget M N P
  rw [rightTarget,← whiskerLeft_comp_assoc,S.left_co,expandRight]
  monoidal

variable {W : C}

theorem left_iff (f : W ⟶ (S.obj M N).A ⊗ P.A) :
    f ≫ S.r.first (S.obj M N) P = f ≫ second (S.obj M N) P ↔
      (f ≫ S.expandLeft M N P) ≫ M.A ◁ S.r.first N P =
        (f ≫ S.expandLeft M N P) ≫ M.A ◁ second N P := by
  rw [assoc,assoc,S.left_first,S.left_second,← assoc,← assoc f (second _ _),cancel_mono]

theorem right_iff (f : W ⟶ M.A ⊗ (S.obj N P).A) :
    f ≫ S.r.first M (S.obj N P) = f ≫ second M (S.obj N P) ↔
      (f ≫ S.expandRight M N P) ≫ S.r.first M N ▷ P.A =
        (f ≫ S.expandRight M N P) ≫ second M N ▷ P.A := by
  rw [assoc,assoc,S.right_first,S.right_second,← assoc,← assoc f (second _ _),cancel_mono]

end Cotensor
end CatLib.Bimonad
