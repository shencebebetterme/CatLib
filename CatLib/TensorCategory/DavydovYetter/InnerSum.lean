/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:03:33 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CoendInput
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Alternating sum of the adjacent merges

The differential on a coend input lacks the last coefficient crossing
which appears only after passage to equivariant Hom.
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
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] [F.Monoidal] [Preadditive D]
  {P R Q P' R' W : D} {n : ℕ}

/-- The first adjacent merge has sign plus. -/
def innerSum : {n : ℕ} → {P R : D} → Family F n P R Q → Family F (n+1) P R Q
  | 0, _, _, _ => 0
  | _+1, P, R, t => fun w =>
    let X := w.1
    let Y := w.2.1
    Sub.sub (change ((α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y)
        (R ◁ δ F X Y ≫ (α_ R _ _).inv)
        (atHead t (X ⊗ Y)) w.2.2)
      (innerSum (atHead t X) w.2)

theorem innerSum_head (t : Family F (n+1) P R Q) (X Y : C) :
    atHead (atHead (innerSum t) X) Y =
      change ((α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y)
        (R ◁ δ F X Y ≫ (α_ R _ _).inv) (atHead t (X ⊗ Y)) -
      atHead (innerSum (atHead t X)) Y := rfl

/-- Counit face minus the alternating sum of adjacent merges. -/
def coendFaces (A : RelativeCenter F) (t : Family F n A.1 (𝟙_ D) Q) :
    Family F (n+1) A.1 (𝟙_ D) Q :=
  fun w => Sub.sub (prepend (F.obj w.1) (A.2.β w.1).hom
    ((ρ_ (F.obj w.1)).hom ≫ (λ_ _).inv) t w.2) (innerSum t w)

theorem coendFaces_head (A : RelativeCenter F) (t : Family F n A.1 (𝟙_ D) Q) (X : C) :
    atHead (coendFaces A t) X =
      prepend (F.obj X) (A.2.β X).hom ((ρ_ (F.obj X)).hom ≫ (λ_ _).inv) t -
        atHead (innerSum t) X := rfl

variable [MonoidalPreadditive D]

theorem innerSum_prepend (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R')
    (t : Family F n P R Q) :
    innerSum (prepend W a b t) = prepend W a b (innerSum t) := by
  induction n generalizing P P' R R' with
  | zero =>
    rw [innerSum, innerSum]
    exact (by simpa only [sub_self] using
      (prepend_sub a b (0 : Family F 1 P R Q) 0).symm)
  | succ n ih =>
    funext w
    suffices atHead (atHead (innerSum (prepend W a b t)) w.1) w.2.1 =
        atHead (atHead (prepend W a b (innerSum t)) w.1) w.2.1 from congrFun this w.2.2
    rw [innerSum_head, atHead_prepend, atHead_prepend, ih, atHead_prepend,
      atHead_prepend, atHead_prepend, innerSum_head, prepend_sub, prepend_merge]

variable [LeftRigidCategory C] [RightRigidCategory D] (p : HopfDouble.Relative F)

theorem innerSum_expand (P : D) (t : Family F n (p P).obj (𝟙_ D) Q) :
    innerSum (expandOne p P t) = expandOne p P (coendFaces (p.free.obj P) t) := by
  funext w
  suffices atHead (atHead (innerSum (expandOne p P t)) w.1) w.2.1 =
      atHead (atHead (expandOne p P (coendFaces (p.free.obj P) t)) w.1) w.2.1 from
    congrFun this w.2.2
  rw [innerSum_head, expandOne_head, expandOne_head, innerSum_prepend,
    atHead_prepend, expandOne_head, atHead_prepend, coendFaces_head, prepend_sub]
  exact congrArg (· - _) (inner_face p t w.1 w.2.1).symm

end CatLib.DavydovYetter.Bar
