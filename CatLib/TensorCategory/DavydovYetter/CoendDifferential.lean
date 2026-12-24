/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:04:22 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.InnerSum
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The bar differential on iterated coend inputs

FGS Lemma 4.3 in curried form. This is an identity on the coend itself,
with no equivariance restriction on the map after the differential.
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

variable [Preadditive D] [MonoidalPreadditive D]
local notation "∂" => CatLib.Bar.d (Comonad.ε (comonad p))

theorem expand_d (f : (Z n A).1 ⟶ Q) :
    expand p (n+1) A ((∂ n A).f ≫ f) = coendFaces A (expand p n A f) := by
  induction n generalizing A with
  | zero =>
    funext w
    change atHead (expand p 1 A ((((T) 0).map ((G).ε.app A)).f ≫ f)) w.1 w.2 =
      atHead (coendFaces A (expand p 0 A f)) w.1 w.2
    rw [expand_counit, coendFaces_head, innerSum]
    exact (sub_zero _).symm
  | succ n ih =>
    have tail : expand p (n+1) ((G).obj A) ((∂ n ((G).obj A)).f ≫ f) =
        coendFaces ((G).obj A) (expand p n ((G).obj A) f) := ih _ _
    rw [CatLib.Bar.d_succ]
    change expand p (n+2) A ((Sub.sub ((((T) (n+1)).map ((G).ε.app A)).f)
      (∂ n ((G).obj A)).f) ≫ f) = _
    erw [Preadditive.sub_comp, expand_sub]
    have e : expand p (n+2) A ((∂ n ((G).obj A)).f ≫ f) =
        innerSum (expand p (n+1) A f) := by
      conv_rhs => rw [expand]
      rw [innerSum_expand]
      exact congrArg (expandOne p A.1) tail
    rw [e]
    funext w
    exact congrArg (· - innerSum (expand p (n+1) A f) w)
      (congrFun (expand_counit p (n+1) A f w.1) w.2)

/-- The equation on the universal dinatural families themselves. -/
theorem coend_differential :
    expand p (n+1) A (∂ n A).f =
      coendFaces A (expand p n A (𝟙 (Z n A).1)) := by
  simpa only [comp_id] using expand_d p n A (𝟙 (Z n A).1)

end CatLib.DavydovYetter.Bar
