/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:11:59 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Representatives
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.Algebra.Group.Units.Equiv

/-! # Outer actions on invertible objects

A tensor autoequivalence acts on `Inv(B) = (Skeleton B)ˣ` by
`[X] ↦ [F(X)]`. Naturality of this action under changes of representative
gives the coefficient group of an outer braided action. This construction
does not require a nondegenerate braiding or a lift of the action.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- The action of the group of braided autoequivalence classes on
isomorphism classes of tensor-invertible objects. -/
def invertibleAction (k B : Type*) [CommSemiring k] [Category* B] [MonoidalCategory B]
    [BraidedCategory B] [Preadditive B] [Linear k B] :
    BraidedAutEquivClass k B →* MulAut (Skeleton B)ˣ where
  toFun := Quotient.lift (fun e : LinearBraidedEquivalence k B B =>
    Units.mapEquiv (Skeleton.mulEquiv e.equiv)) (by
      rintro e f ⟨t,_⟩
      apply MulEquiv.ext
      intro x
      exact Units.ext (toSkeleton_eq_toSkeleton_iff.mpr ⟨t.app ((fromSkeleton B).obj x.val)⟩))
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact Units.ext (toSkeleton_fromSkeleton_obj x.val)
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b fun e f => ?_
    apply MulEquiv.ext
    intro x
    let Y := f.equiv.functor.obj ((fromSkeleton B).obj x.val)
    exact Units.ext (toSkeleton_eq_toSkeleton_iff.mpr
      ⟨e.equiv.functor.mapIso (fromSkeletonToSkeletonIso Y).symm⟩)

variable {k B : Type*} [CommSemiring k] [Category* B] [MonoidalCategory B]
  [BraidedCategory B] [Preadditive B] [Linear k B] {G : Type*} [Group G]
  (ρ : G →* BraidedAutEquivClass k B)

/-- The `G`-module of invertible objects with action induced by `ρ`. -/
abbrev invertibleCoefficients : G →* MulAut (Skeleton B)ˣ :=
  (invertibleAction k B).comp ρ

variable {ρ}

/-- Compute the coefficient action with any choice of actual functors `T_g`. -/
theorem Representatives.invertibleCoefficients_apply (R : Representatives ρ)
    (g : G) (x : (Skeleton B)ˣ) :
    invertibleCoefficients ρ g x = Units.mapEquiv (Skeleton.mulEquiv (R.T g).equiv) x := by
  change invertibleAction k B (ρ g) x = _
  rw [← R.represents g]
  rfl

/-- On an object representing `x`, the class of `g · x` is the class of `T_g X`. -/
theorem Representatives.invertibleCoefficients_val (R : Representatives ρ)
    (g : G) (x : (Skeleton B)ˣ) (X : B) (h : x.val = toSkeleton X) :
    (invertibleCoefficients ρ g x).val = toSkeleton ((R.F g).obj X) := by
  rw [R.invertibleCoefficients_apply]
  change toSkeleton ((R.F g).obj ((fromSkeleton B).obj x.val)) = _
  rw [h]
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(R.F g).mapIso (fromSkeletonToSkeletonIso X)⟩

end CatLib.BraidedAutEquivClass
