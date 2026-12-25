/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:49:36 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ContractWord
public import CatLib.TensorCategory.DavydovYetter.DinaturalComplex
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # GHS (3.33) directly on the dinatural components

The first and last maps contract with the corresponding half-braiding.
Each middle map merges adjacent inputs, using the tensorator on one
side and the dual of its inverse on the other.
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

open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] [F.Monoidal] [RightRigidCategory D] [Preadditive D]
  (A B : RelativeCenter F)

/-- All faces after the leading contraction. At the last letter the
evaluation pairs that letter with the target crossing. -/
def other : {n : ℕ} → {P R : D} → Diagonal F n P R B.1 → Diagonal F (n+1) P R B.1
  | 0, P, R, g => fun w =>
    let X := F.obj w.1
    separate R X (P ⊗ X) ≫ Xᘁ ◁ ((α_ (Rᘁ) P X).inv ≫ g w.2 ▷ X) ≫
      (tensorLeftHomEquiv _ X (Xᘁ) _).symm (B.2.β w.1).hom
  | _+1, P, R, g => fun w =>
    let X := w.1
    let Y := w.2.1
    Sub.sub (parameter F ((α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y)
        (R ◁ δ F X Y ≫ (α_ R (F.obj X) (F.obj Y)).inv) w.2.2 ≫
        g (X ⊗ Y, w.2.2))
      (other (fixHead g X) w.2)

/-- The alternating sum on the dinatural side. -/
def boundary (g : Diagonal F n A.1 (𝟙_ D) B.1) : Diagonal F (n+1) A.1 (𝟙_ D) B.1 :=
  fun w => Sub.sub (contractWord F (F.obj w.1) (A.2.β w.1).hom
    ((ρ_ (F.obj w.1)).hom ≫ (λ_ (F.obj w.1)).inv) w.2 ≫ g w.2) (other B g w)

variable [MonoidalPreadditive D]

theorem bend_other (t : Family F n P R B.1) :
    bend (remaining B t) = other B (bend t) := by
  induction n generalizing P R with
  | zero =>
    funext w
    exact last_mate (t w.2) (B.2.β w.1).hom
  | succ n ih =>
    funext w
    let X := w.1
    let Y := w.2.1
    let s := change ((α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y)
      (R ◁ δ F X Y ≫ (α_ R _ _).inv) (atHead t (X ⊗ Y))
    change bend (s - atHead (remaining B (atHead t X)) Y) w.2.2 = _
    rw [bend_sub, Pi.sub_apply]
    unfold s
    exact congrArg₂ Sub.sub (bend_change _ _ (atHead t (X ⊗ Y)) w.2.2)
      (congrFun (ih (atHead t X)) w.2)

theorem bend_boundary (t : Family F n A.1 (𝟙_ D) B.1) :
    bend (differential A B t) = boundary A B (bend t) := by
  funext w
  let X := w.1
  let s := prepend (F.obj X) (A.2.β X).hom
    ((ρ_ (F.obj X)).hom ≫ (λ_ (F.obj X)).inv) t
  change bend (s - atHead (remaining B t) X) w.2 = _
  rw [bend_sub, Pi.sub_apply]
  exact congrArg₂ Sub.sub (bend_prepend _ _ t w.2) (congrFun (bend_other B t) w)

variable (k : Type*) [CommRing k] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] (p : HopfDouble.Relative F)

/-- The differential in the actual cochain complex is (3.33). -/
theorem dinatD_formula (g : dinatTerm k A B n) :
    (dinatD k p A B n g).val = boundary A B g.val := by
  rw [dinatD_apply, bend_boundary, bend_unbend]

omit [Preadditive D] [MonoidalPreadditive D] in
/-- GHS (3.17), in all degrees. The inner universal component and
the dual reversal are expressed by the first contraction. -/
theorem inclusion_succ (V : D) (X : C) (w : Word C n) :
    inclusion p (n+1) V (X,w) =
      contractWord F (F.obj X) ((p V).part.app X) ((moveUnit F).hom.app X) w ≫
        inclusion p n (p V).obj w ≫ (inside p V n).hom := by
  rw [inclusion, evaluate, comp_id, inclusion_comp]
  exact bend_prepend _ _ _ w

end Inputs
end CatLib.DavydovYetter.Bar
