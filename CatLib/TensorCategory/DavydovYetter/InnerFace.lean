/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:08:59 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Tail
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The two innermost universal families and the multiplication face

The centralizer hexagon produces the two tensorators of the functor.
The oplax one moves across the full suffix by naturality of whiskering.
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

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F)

local notation "u[" X "]" => (Iso.hom (ρ_ X) ≫ Iso.inv (λ_ X))

omit [LeftRigidCategory C] in
theorem inner_face {P Q : D} {n : ℕ}
    (t : Family F n (p P).obj (𝟙_ D) Q) (X Y : C) :
    prepend (F.obj X) (((p P).part.app X) ▷ F.obj Y ≫ (α_ _ _ _).hom)
      ((α_ _ _ _).inv ≫ u[F.obj X] ▷ F.obj Y)
      (prepend (F.obj Y) (p.crossing P Y) u[F.obj Y] t) =
    change ((α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y)
      ((𝟙_ D) ◁ δ F X Y ≫ (α_ _ _ _).inv)
      (prepend (F.obj (X ⊗ Y)) ((p P).part.app (X ⊗ Y)) u[F.obj (X ⊗ Y)] t) := by
  rw [prepend_prepend, change_prepend, assoc, p.cross_assoc]
  simp only [HopfDouble.Relative.l, HopfDouble.Relative.r, assoc,
    Iso.hom_inv_id, comp_id]
  rw [← assoc _ ((p P).part.app (X ⊗ Y)), ← assoc _ _ (δ F X Y ▷ (p P).obj),
    prepend_slide]
  congr 1
  monoidal

variable [Preadditive D]

omit [LeftRigidCategory C] [RightRigidCategory D] in
theorem differential_head (A B : RelativeCenter F) {n : ℕ}
    (t : Family F n A.1 (𝟙_ D) B.1) (X : C) :
    atHead (differential A B t) X =
      prepend (F.obj X) (A.2.β X).hom u[F.obj X] t - atHead (remaining B t) X := rfl

variable [MonoidalPreadditive D]

/-- After removing the first coend, all remaining faces form
the differential for the free source. -/
theorem remaining_expand (P : D) (B : RelativeCenter F) {n : ℕ}
    (t : Family F n (p P).obj (𝟙_ D) B.1) :
    remaining B (expandOne p P t) = expandOne p P (differential (p.free.obj P) B t) := by
  funext w
  suffices atHead (atHead (remaining B (expandOne p P t)) w.1) w.2.1 =
      atHead (atHead (expandOne p P (differential (p.free.obj P) B t)) w.1) w.2.1 from
    congrFun this w.2.2
  rw [remaining_head, expandOne_head, expandOne_head, remaining_prepend,
    atHead_prepend, expandOne_head, atHead_prepend, differential_head, prepend_sub]
  exact congrArg (· - _) (inner_face p t w.1 w.2.1).symm

end CatLib.DavydovYetter.Bar
