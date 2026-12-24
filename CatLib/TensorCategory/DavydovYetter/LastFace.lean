/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:09:46 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.FirstFace
public import CatLib.TensorCategory.DavydovYetter.InnerFace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The last face on zero-cochains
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


variable [Preadditive D]

local notation "G" => comonad p


theorem last_face (A B : RelativeCenter F) (f : source p 0 A ⟶ B) :
    read p 1 A B ((G).ε.app ((G).obj A) ≫ f) = remaining B (read p 0 A B f) := by
  funext w
  let X := w.1
  let Z := (G).obj A
  change (p A.1).part.app X ≫ F.obj X ◁ (p.unit Z.1 ≫ (p.counit Z ≫ f.f) ≫
    (λ_ B.1).inv) ≫ (α_ _ _ _).inv ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ▷ B.1 =
    (p.unit A.1 ≫ f.f ≫ (λ_ B.1).inv) ▷ F.obj X ≫ (α_ _ _ _).hom ≫
      (𝟙_ D) ◁ (B.2.β X).hom ≫ (α_ _ _ _).inv
  rw [assoc (p.counit Z), ← assoc (p.unit Z.1), p.unit_counit, id_comp]
  have h : (p A.1).part.app X ≫ F.obj X ◁ f.f =
      p.unit A.1 ▷ F.obj X ≫ f.f ▷ F.obj X ≫ (B.2.β X).hom := by
    rw [f.comm X, ← p.unit_crossing A.1 X, assoc]
    rfl
  simp only [whiskerLeft_comp, assoc]
  rw [← assoc, h]
  monoidal

end CatLib.DavydovYetter.Bar
