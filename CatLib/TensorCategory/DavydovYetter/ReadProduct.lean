/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:32:10 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Concatenate
public import CatLib.TensorCategory.DavydovYetter.FirstFace
public import CatLib.CategoryTheory.Homological.Bar.YonedaLift
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The unsigned product is juxtaposition of the two blocks

Coextension under a free–forgetful comonad is the free functor
applied to the adjoint transpose. Thus the innermost variable
can be separated repeatedly, for any degree of either cochain.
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

variable (n m : ℕ) (A B E : RelativeCenter F)

theorem coextend_free (g : source p 0 A ⟶ B) :
    CatLib.Bar.coextend (G) g = p.free.map (p.unit A.1 ≫ g.f) := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- Block formula without signs. The equality holds even before
restricting either factor to cocycles. -/
theorem read_extendAt (g : source p m A ⟶ B) (f : source p n B ⟶ E) :
    read p (n+m) A E (CatLib.Bar.extendAt (G) n m g ≫ f) =
      concat (read p n B E f) (read p m A B g) := by
  induction m generalizing A with
  | zero =>
    erw [CatLib.Bar.extendAt_zero, coextend_free p A B,
      read_free p n (A := B) (A' := A), ← concat_unit]
    simp only [assoc]
    rfl
  | succ m ih =>
    funext w
    suffices atHead (n := n+m)
        (read p (n+(m+1)) A E (CatLib.Bar.extendAt (G) n (m+1) g ≫ f)) w.1 =
        atHead (n := n+m) (concat (read p n B E f) (read p (m+1) A B g)) w.1 from
      congrFun this w.2
    erw [read_head p (n+m), CatLib.Bar.extendAt_succ, ih ((G).obj A) g, concat_head,
      read_head, prepend_concat]

end CatLib.DavydovYetter.Bar
