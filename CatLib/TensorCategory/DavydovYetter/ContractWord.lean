/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:48:55 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.SeparateMates
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Dual input maps for the first face and the interior faces

Changing parameters acts contravariantly on the dual word. Moving a
prefix across the output tensor introduces one evaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}

variable [RightRigidCategory D] {W : D}

/-- Fix a variable without altering the tensor products. -/
abbrev fixHead (g : Diagonal F (n+1) P R Q) (X : C) :
    Diagonal F n (P ⊗ F.obj X) (R ⊗ F.obj X) Q := fun x => g (X,x)

/-- Reindex the two parameters at the start of a tuple. -/
def parameter (F : C ⥤ D) (a : P' ⟶ P) (b : R ⟶ R') (x : Word C n) :
    (product F n R' x)ᘁ ⊗ product F n P' x ⟶ (product F n R x)ᘁ ⊗ product F n P x :=
  (act F b (ids n x))ᘁ ▷ _ ≫ _ ◁ act F a (ids n x)

theorem bend_change (a : P' ⟶ P) (b : R ⟶ R') (t : Family F n P R Q) (x : Word C n) :
    bend (change a b t) x = parameter F a b x ≫ bend t x := by
  rw [bend, bend, change_act, parameter, assoc, ← tensorLeftHomEquiv_symm_naturality,
    HopfDouble.slide, assoc]

/-- Contract the first letter against its dual, carrying the two
maps of parameters through the remaining tensor factors. -/
def contractWord (F : C ⥤ D) (W : D) : {n : ℕ} → {P R P' R' : D} →
    (P' ⟶ W ⊗ P) → (W ⊗ R ⟶ R') → (x : Word C n) →
    ((product F n R' x)ᘁ ⊗ product F n P' x ⟶ (product F n R x)ᘁ ⊗ product F n P x)
  | 0, _, _, _, _, a, b, _ => contract a b
  | n+1, P, R, P', R', a, b, x =>
    let X := F.obj x.1
    @contractWord F W n (P ⊗ X) (R ⊗ X) (P' ⊗ X) (R' ⊗ X)
      (a ▷ X ≫ (α_ W P X).hom) ((α_ W R X).inv ≫ b ▷ X) x.2

theorem bend_prepend (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (t : Family F n P R Q)
    (x : Word C n) :
    bend (prepend W a b t) x = contractWord F W a b x ≫ bend t x := by
  induction n generalizing P R P' R' with
  | zero => exact contract_mate a b (t x)
  | succ n ih =>
    exact ih (a ▷ F.obj x.1 ≫ (α_ W P _).hom) ((α_ W R _).inv ≫ b ▷ F.obj x.1)
      (atHead t x.1) x.2

theorem bend_sub [Preadditive D] [MonoidalPreadditive D] (s t : Family F n P R Q) :
    bend (s - t) = bend s - bend t := by
  funext w
  let Y := (product F n R w)ᘁ
  have e : Y ◁ (s w - t w) = Y ◁ s w - Y ◁ t w := (tensorLeft Y).map_sub
  dsimp [Y] at e
  simp only [Pi.sub_apply, bend, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, e,
    Preadditive.sub_comp]

end Inputs
end CatLib.DavydovYetter.Bar
