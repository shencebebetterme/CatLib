/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:19:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.TensorMates
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.RestrictedPair
public import CatLib.CategoryTheory.Monoidal.Bimonad.LeftAntipode
public import CatLib.CategoryTheory.Monoidal.Bimonad.RightAntipode

/-! # The two one-sided dual crossings -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C}
local notation "F" => T.toFunctor
local notation "μ₀" => T.μ.app
local notation "η₀" => T.η.app
variable [IsBimonad T]
open Functor.OplaxMonoidal IsBimonad
variable {X Y Z U V W : C}
open Bimonad
set_option maxHeartbeats 650000

section
variable [LeftRigidCategory C] (s : RightAntipode T) [ExactPairing X Y]

def dualR (p : Pass T X X) : Pass T Y Y where
  app A := turnR (p.app (ᘁ(T.obj A)) ≫ s.app A ▷ X)
  naturality A B f := by
    change Y ◁ f ≫ _ = _ ≫ T.map f ▷ Y
    rw [← turnR_post,← turnR_pre,assoc,← comp_whiskerRight,← s.natural,comp_whiskerRight]
    have n : X ◁ (ᘁ(T.map f)) ≫ p.app (ᘁ(T.obj A)) =
        p.app (ᘁ(T.obj B)) ≫ T.map (ᘁ(T.map f)) ▷ X := p.naturality _
    rw [← assoc (X ◁ _),n,assoc]

theorem dualR_free (p : Pass T X X) (A : C) :
    (restrict (dualR (Y := Y) s p)).app (T.free.obj A) =
      turnR (p.app (ᘁ(T.obj A)) ≫ s.action (T.free.obj A) ▷ X) := by
  change turnR (Y := Y) (p.app (ᘁ(T.obj (T.obj A))) ≫ s.app (T.obj A) ▷ X) ≫
    (μ₀) A ▷ Y = _
  rw [← turnR_pre]
  have n : X ◁ (ᘁ((μ₀) A)) ≫ p.app (ᘁ(T.obj (T.obj A))) =
      p.app (ᘁ(T.obj A)) ≫ T.map (ᘁ((μ₀) A)) ▷ X := p.naturality _
  rw [← assoc,n,assoc,← comp_whiskerRight]
  rfl

theorem acrossR (p : Pass T X X) (hu : UnitLaw X p) (ht : TensorLaw X p) (A : C) :
    Across (X := X) (Y := Y) (A := T.obj A)
      ((restrict p).app (T.free.obj A)) ((restrict (dualR s p)).app (T.free.obj A)) := by
  rw [dualR_free]
  let : HasRightDual X := ⟨Y⟩
  let M := T.free.obj A
  let N := Compatible.first M (s.compatible M)
  let : ExactPairing N.A M.A := HasLeftDual.exact (Y := M.A)
  have w := along p hu ht N M (s.compatible M)
  let g : X ⊗ (ᘁ(T.obj A)) ⟶ (ᘁ(T.obj A)) ⊗ X := (restrict p).app N
  exact turn_right (g := g) w
    (@rightAdjointMate_comp_evaluation C _ _ _ _ hasRightDualTensor hasRightDualTensor g)
    (@coevaluation_comp_rightAdjointMate C _ _ _ _ hasRightDualTensor hasRightDualTensor g)

end

section
variable [RightRigidCategory C] (s : LeftAntipode T) [ExactPairing Y X]

def dualL (p : Pass T X X) : Pass T Y Y where
  app A := turnL (p.app ((T.obj A)ᘁ) ≫ s.app A ▷ X)
  naturality A B f := by
    change Y ◁ f ≫ _ = _ ≫ T.map f ▷ Y
    rw [← turnL_post,← turnL_pre,assoc,← comp_whiskerRight,← s.natural,comp_whiskerRight]
    have n : X ◁ ((T.map f)ᘁ) ≫ p.app ((T.obj A)ᘁ) =
        p.app ((T.obj B)ᘁ) ≫ T.map ((T.map f)ᘁ) ▷ X := p.naturality _
    rw [← assoc (X ◁ _),n,assoc]

theorem dualL_free (p : Pass T X X) (A : C) :
    (restrict (dualL (Y := Y) s p)).app (T.free.obj A) =
      turnL (p.app ((T.obj A)ᘁ) ≫ s.action (T.free.obj A) ▷ X) := by
  change turnL (Y := Y) (p.app ((T.obj (T.obj A))ᘁ) ≫ s.app (T.obj A) ▷ X) ≫
    (μ₀) A ▷ Y = _
  rw [← turnL_pre]
  have n : X ◁ (((μ₀) A)ᘁ) ≫ p.app ((T.obj (T.obj A))ᘁ) =
      p.app ((T.obj A)ᘁ) ≫ T.map (((μ₀) A)ᘁ) ▷ X := p.naturality _
  rw [← assoc,n,assoc,← comp_whiskerRight]
  rfl

theorem acrossL (p : Pass T X X) (hu : UnitLaw X p) (ht : TensorLaw X p) (A : C) :
    Across (Y := X) (X := Y) (A := T.obj A)
      ((restrict (dualL s p)).app (T.free.obj A)) ((restrict p).app (T.free.obj A)) := by
  rw [dualL_free]
  let : HasLeftDual X := ⟨Y⟩
  let M := T.free.obj A
  let N := Compatible.second M (s.compatible M)
  let : ExactPairing M.A N.A := HasRightDual.exact (X := M.A)
  have w := along p hu ht M N (s.compatible M)
  let g : X ⊗ ((T.obj A)ᘁ) ⟶ ((T.obj A)ᘁ) ⊗ X := (restrict p).app N
  have : IsIso g := w.isIso
  exact turn_left (g := g) w
    (@leftAdjointMate_comp_evaluation C _ _ _ _ hasLeftDualTensor hasLeftDualTensor g)
    (@coevaluation_comp_leftAdjointMate C _ _ _ _ hasLeftDualTensor hasLeftDualTensor g)

end

end Centralizer
end CatLib.HopfDouble
