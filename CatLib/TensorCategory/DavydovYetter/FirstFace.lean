/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:01:51 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Read
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Naturality in the source and the first bar face

The counit of the free–forgetful adjunction evaluated on the
universal family is the half-braiding of the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F)

local notation "G" => comonad p
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))

variable (n : ℕ) {A A' : RelativeCenter F} (B : RelativeCenter F)

theorem read_free (a : A'.1 ⟶ A.1) (f : source p n A ⟶ B) :
    read p n A' B (((T) n).map (p.free.map a) ≫ f) =
      change a (𝟙 _) (read p n A B f) := by
  induction n generalizing A A' with
  | zero =>
    funext w
    change p.unit A'.1 ≫ (p.map a ≫ f.f) ≫ (λ_ B.1).inv =
      a ≫ (p.unit A.1 ≫ f.f ≫ (λ_ B.1).inv) ≫ 𝟙 (𝟙_ D) ▷ B.1
    rw [id_whiskerRight, comp_id, assoc, p.unit_natural_assoc]
  | succ n ih =>
    funext w
    let X := w.1
    have e := ih (A := (G).obj A) (A' := (G).obj A') (p.map a) f
    have h := congrArg (prepend (F.obj X) ((p A'.1).part.app X)
      ((moveUnit F).hom.app X)) e
    rw [prepend_change, whiskerLeft_id, id_comp] at h
    change prepend (F.obj X) _ _ _ =
      prepend (F.obj X) ((p A'.1).part.app X ≫ F.obj X ◁ p.map a) _ _ at h
    rw [p.natural] at h
    have k := congrFun h w.2
    change _ = change (a ▷ F.obj X) (𝟙 (𝟙_ D) ▷ F.obj X)
      (atHead (read p (n+1) A B f) X) w.2
    rw [read_head, change_prepend, id_whiskerRight, comp_id]
    exact k

theorem read_map (a : A' ⟶ A) (f : source p n A ⟶ B) :
    read p n A' B (((T) (n+1)).map a ≫ f) =
      change a.f (𝟙 _) (read p n A B f) :=
  read_free p n (A' := A') (A := A) B a.f f

variable (A)

theorem first_face (f : source p n A ⟶ B) (X : C) :
    atHead (read p (n+1) A B (((T) (n+1)).map ((G).ε.app A) ≫ f)) X =
      prepend (F.obj X) (A.2.β X).hom ((ρ_ (F.obj X)).hom ≫ (λ_ (F.obj X)).inv)
        (read p n A B f) := by
  rw [read_head, read_map, prepend_change, whiskerLeft_id, id_comp]
  erw [p.counit_spec A X]
  rfl

end CatLib.DavydovYetter.Bar
