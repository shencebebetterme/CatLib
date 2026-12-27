/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:17:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneProjective
public import CatLib.TensorCategory.Module.RelativeDeligneExact
public import CatLib.CategoryTheory.Abelian.ProjectiveRightExact

/-! # Insertion in the middle of a relative Deligne product

At a projective pair the middle insertion is projective as a right
exact functor, by the projective probes of the simple objects.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] LeftActionModules.rightAction monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v u w z t
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    {N : Type z} [Category.{t} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] {P : Type (max t z)} [Category.{t} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{t,max t z} (C := C) (M := M) (N := N) (P := P) k)

open scoped MonoidalLeftAction MonoidalRightAction
noncomputable section

local notation "R" m:max => mopFunctor C ⋙ actionRight Cᴹᵒᵖ m

/-- Insert one object of the acting category between a pair. -/
def middle (m : M) (n : N) : RightExactLinearFunctor k C P := by
  let : (mopFunctor C).IsEquivalence := inferInstanceAs (unmopEquiv C).inverse.IsEquivalence
  let := LinearModuleCategory.linear_right (k := k) (C := Cᴹᵒᵖ) m
  let := LinearModuleCategory.rightExact_right (k := k) (C := Cᴹᵒᵖ) m
  exact ⟨(R m) ⋙ T.tensor.obj.first n, rightExactLinear_comp k P
    ⟨inferInstanceAs (PreservesFiniteColimits (R m)), inferInstanceAs ((R m).Linear k)⟩
    (T.tensor.property.1 n)⟩

theorem middle_leftExact (m : M) (n : N) :
    PreservesFiniteLimits (T.middle m n).obj := by
  let : (mopFunctor C).IsEquivalence := inferInstanceAs (unmopEquiv C).inverse.IsEquivalence
  let := LinearModuleCategory.leftExact_right (k := k) (C := Cᴹᵒᵖ) m
  let := T.exterior_biexact.1 n
  exact inferInstanceAs (PreservesFiniteLimits ((R m) ⋙ T.tensor.obj.first n))

theorem projective_middle_obj (m : M) (n : N) [Projective m] [Projective n] (X : C) :
    Projective ((T.middle m n).obj.obj X) := by
  let := projective_translate (mop X) m
  exact T.projective_tensor ((mop X) ⊙ₗ m) n

end
/-- The functor inserting an object between two projectives is itself
projective among right exact linear functors. -/
theorem projective_middle [IsAlgClosed k] {N : Type z} [Category.{v} N] [Abelian N] [Linear k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    {P : Type (max v z)} [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max v z} (C := C) (M := M) (N := N) (P := P) k)
    (m : M) (n : N) [Projective m] [Projective n] : Projective (T.middle m n) := by
  let := T.middle_leftExact m n
  exact ProjectiveEvaluation.projective_of_exact (SimpleProjectiveCovers.choose k C)
    (T.middle m n) (fun i => T.projective_middle_obj m n i.rep) (split_of_isAlgClosed C k)

end CatLib.RelativeDeligneTensorProduct
