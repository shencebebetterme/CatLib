/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:10:28 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.LastFace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Compatibility of the two differentials in all degrees

The bar differential starts at the innermost occurrence of the
comonad. Splitting off its first summand leaves the differential
on the free source with the opposite sign.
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


variable [Preadditive D] [MonoidalPreadditive D]

local notation "G" => comonad p
local notation "∂" => CatLib.Bar.d (Comonad.ε (comonad p))


variable (n : ℕ) (A B : RelativeCenter F)

theorem read_sub (f g : source p n A ⟶ B) :
    read p n A B (f - g) = read p n A B f - read p n A B g := by
  induction n generalizing A with
  | zero =>
    funext w
    simp only [Pi.sub_apply, read_zero]
    change p.unit A.1 ≫ (f.f - g.f) ≫ _ = _
    rw [Preadditive.sub_comp, Preadditive.comp_sub]
  | succ n ih =>
    funext w
    suffices atHead (read p (n+1) A B (f - g)) w.1 =
        atHead (read p (n+1) A B f) w.1 - atHead (read p (n+1) A B g) w.1 from
      congrFun this w.2
    rw [read_head, read_head, read_head]
    erw [ih, prepend_sub]

theorem read_d_of_tail (f : source p n A ⟶ B)
    (h : read p (n+1) A B ((∂) n ((G).obj A) ≫ f) = remaining B (read p n A B f)) :
    read p (n+1) A B ((∂) (n+1) A ≫ f) = differential A B (read p n A B f) := by
  rw [CatLib.Bar.d_succ, Preadditive.sub_comp, read_sub, h]
  funext w
  exact congrArg (· - remaining B (read p n A B f) w)
    (congrFun (first_face p n A B f w.1) w.2)

/-- The bar coboundary on central morphisms becomes the alternating sum
of both coefficient crossings and all tensor-product faces. -/
theorem read_d (f : source p n A ⟶ B) :
    read p (n+1) A B ((∂) (n+1) A ≫ f) = differential A B (read p n A B f) := by
  induction n generalizing A with
  | zero => exact read_d_of_tail p 0 A B f (last_face p A B f)
  | succ n ih =>
    apply read_d_of_tail
    rw [read_succ, read_succ p n A, remaining_expand]
    exact congrArg (expandOne p A.1) (ih ((G).obj A) f)

end CatLib.DavydovYetter.Bar
