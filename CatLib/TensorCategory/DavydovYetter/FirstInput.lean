/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:06:38 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.UnitInputs
public import CatLib.TensorCategory.DavydovYetter.Concatenate
public import CatLib.TensorCategory.DavydovYetter.FirstFace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The innermost degeneracy as evaluation at the unit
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

variable {n : ℕ} {P R Q P' R' : D}

theorem change_injective (a : P' ⟶ P) (b : R ⟶ R') [IsIso a] [IsIso b] :
    Function.Injective (change (F := F) (n := n) (Q := Q) a b) := by
  induction n generalizing P P' R R' with
  | zero =>
    intro s t h
    funext w
    have e : a ≫ s w ≫ b ▷ Q = a ≫ t w ≫ b ▷ Q := congrFun h w
    exact (cancel_mono _).mp ((cancel_epi _).mp e)
  | succ n ih =>
    intro s t h
    funext w
    apply congrFun (ih (a ▷ F.obj w.1) (b ▷ F.obj w.1)
      (a₁ := atHead s w.1) (a₂ := atHead t w.1) ?_) w.2
    exact congrArg (fun u => atHead u w.1) h

open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] [F.Monoidal] (p : HopfDouble.Relative F)

/-- The unit variable is precisely the unit of the free–forgetful
adjunction, after identifying the unit factors at input and output. -/
theorem expandOne_at_unit (t : Family F n (p P).obj (𝟙_ D) Q) :
    change ((ρ_ P).inv ≫ P ◁ ε F) ((λ_ _).hom ≫ η F)
      (atHead (expandOne p P t) (𝟙_ C)) = change (p.unit P) (𝟙 _) t := by
  rw [expandOne_head, change_prepend, ← prepend_unit, HopfDouble.Relative.unit]
  have b : ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (λ_ _).hom ≫ η F =
      η F ▷ 𝟙_ D ≫ (λ_ _).hom ≫ 𝟙 _ := by monoidal
  rw [b, ← prepend_slide]
  congr 1
  monoidal

end CatLib.DavydovYetter.Bar
