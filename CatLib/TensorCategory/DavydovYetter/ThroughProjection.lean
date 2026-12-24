/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:10:35 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ProjectionLetter
public import CatLib.TensorCategory.DavydovYetter.CoendInput
public import CatLib.TensorCategory.DavydovYetter.FirstFace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The right projection on iterated coends and cochains

These formulas include degree zero and arbitrary input objects. They
compute the projection of Faitg, Gainutdinov and Schweigert, Proposition 4.4.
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
variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (n : ℕ) (A : RelativeCenter F) {Q : D}
local notation "G" => comonad p
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))
local notation "Z" => fun n A => CategoryTheory.Functor.obj ((T) n) A

variable (V : RelativeCenter F)

/-- The projection on the iterated coend is given by crossing all the letters. -/
theorem expand_projection (f : (Z n A).1 ⟶ Q) :
    expand p n (A ⊗ V) (((projectRight p V).iterate n A).hom.f ≫ f ▷ V.1) =
      through V (expand p n A f) := by
  induction n generalizing A with
  | zero =>
    funext w
    rw [through_zero]
    change (𝟙 _ ≫ f ▷ V.1) ≫ (λ_ _).inv = (f ≫ (λ_ _).inv) ▷ V.1 ≫ (α_ _ _ _).hom
    monoidal
  | succ n ih =>
    funext w
    suffices atHead (expand p (n+1) (A ⊗ V)
        (((projectRight p V).iterate (n+1) A).hom.f ≫ f ▷ V.1)) w.1 =
        atHead (through V (expand p (n+1) A f)) w.1 from congrFun this w.2
    rw [through_head, expand_head, expand_head, through_prepend, change_prepend, comp_id]
    change prepend _ _ _ (expand p n ((G).obj (A ⊗ V))
      (((((T) n).map (rightMap p A V)).f ≫
        ((projectRight p V).iterate n ((G).obj A)).hom.f) ≫ f ▷ V.1)) = _
    rw [assoc, expand_map, ih, prepend_change, whiskerLeft_id, id_comp]
    erw [part_rightMap p A V]

/-- Tensoring a bar cochain with a central coefficient, in tuple coordinates. -/
theorem read_projection (B : RelativeCenter F) (f : source p n A ⟶ B) :
    read p n (A ⊗ V) (B ⊗ V) (((projectRight p V).iterate (n+1) A).hom ≫ f ▷ V) =
      through V (read p n A B f) := by
  induction n generalizing A with
  | zero =>
    funext w
    rw [through_zero, read_zero, read_zero, CatLib.Bar.Interchange.iterate_succ]
    change p.unit (A.1 ⊗ V.1) ≫ (((rightMap p A V).f ≫ 𝟙 _) ≫ f.f ▷ V.1) ≫ (λ_ _).inv = _
    rw [comp_id, assoc, unit_rightMap_assoc]
    monoidal
  | succ n ih =>
    funext w
    suffices atHead (read p (n+1) (A ⊗ V) (B ⊗ V)
        (((projectRight p V).iterate (n+1+1) A).hom ≫ f ▷ V)) w.1 =
        atHead (through V (read p (n+1) A B f)) w.1 from congrFun this w.2
    rw [through_head, read_head, read_head, through_prepend, change_prepend, comp_id,
      CatLib.Bar.Interchange.iterate_succ, assoc]
    erw [read_map, ih, prepend_change, whiskerLeft_id, id_comp, part_rightMap p A V]

end CatLib.DavydovYetter.Bar
