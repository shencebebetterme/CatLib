/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:05:16 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Pullback
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Sliding a central coefficient across a word

Each input is crossed separately, with the word left-associated.
The resulting isomorphism includes the empty word.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable {n m : ℕ} {P P' R R' Q B W : D}
  [MonoidalCategory C] [F.Monoidal] (V : RelativeCenter F)

/-- Cross the next letter on the right of a parameter object. -/
def cross (P : D) (X : C) : (P ⊗ V.1) ⊗ F.obj X ≅ (P ⊗ F.obj X) ⊗ V.1 :=
  α_ P _ _ ≪≫ whiskerLeftIso P (V.2.β X) ≪≫ (α_ P _ _).symm

theorem cross_hom (P : D) (X : C) :
    (cross V P X).hom = (α_ P _ _).hom ≫ P ◁ (V.2.β X).hom ≫ (α_ P _ _).inv := rfl

instance onWord_iso (F : C ⥤ D) (f : P ⟶ P') [IsIso f] (w : Word C n) :
    IsIso (onWord F f w) := by
  induction n generalizing P P' with
  | zero => exact inferInstanceAs (IsIso f)
  | succ n ih => exact ih (f ▷ F.obj w.1) w.2

/-- The half-braiding past the entire tuple of inputs. -/
def slide : {n : ℕ} → (P : D) → (w : Word C n) →
    product F n (P ⊗ V.1) w ≅ product F n P w ⊗ V.1
  | 0, _, _ => Iso.refl _
  | _+1, P, w =>
    asIso (onWord F (cross V P w.1).hom w.2) ≪≫ slide (P ⊗ F.obj w.1) w.2

/-- Tensor on the right by `V` after moving `V` through all the inputs. -/
def through (t : Family F n P R Q) : Family F n (P ⊗ V.1) R (Q ⊗ V.1) :=
  fun w => (slide V P w).hom ≫ t w ▷ V.1 ≫ (α_ _ _ _).hom

theorem through_zero (t : Family F 0 P R Q) (w : Word C 0) :
    through V t w = t w ▷ V.1 ≫ (α_ R Q V.1).hom := id_comp _

theorem through_head (t : Family F (n+1) P R Q) (X : C) :
    atHead (through V t) X = change (cross V P X).hom (𝟙 _)
      (through V (atHead t X)) := by
  funext w
  rw [change_source]
  change (onWord F (cross V P X).hom w ≫ (slide V (P ⊗ F.obj X) w).hom) ≫ _ = _
  exact assoc _ _ _

end CatLib.DavydovYetter.Bar
