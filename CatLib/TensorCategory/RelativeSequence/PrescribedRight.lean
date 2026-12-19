/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:47:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeModelTransport
public import CatLib.TensorCategory.RelativeSequence.RightComparison

/-! # The exterior pairing of a prescribed right action -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open FreeModulePresentation
variable {k : Type v} [Field k] {C M : Type*} {W : Type (v+1)}
    [Category.{v} C] [Category.{v} M] [Category.{v} W]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian W] [Linear k W]
    (T : DeligneTensorProduct.{v,v+1} k C M W)

/-- A coherent comparison of right actions already identifies the free
generating family, with no further choice of product equivalence. -/
def pair_of_right (t : MonoidalLeftAction Cᴹᵒᵖ W)
    (z : @Functor.LeftLinear W W _ _ (𝟭 W) Cᴹᵒᵖ _ _ (rightAction T) t) :
    letI := t
    FreeModulePresentation.pair Cᴹᵒᵖ (slice T) ≅ ((unmopFunctor C).prod (𝟭 M)) ⋙ T.tensor.obj := by
  let := rightAction T
  let w : FreeModulePresentation.pair Cᴹᵒᵖ (slice T) ≅ ((unmopFunctor C).prod (𝟭 M)) ⋙ T.tensor.obj :=
    Functor.isoWhiskerLeft ((unmopFunctor C).prod (𝟭 M))
      (Functor.uncurry.mapIso (sliceIso T) ≪≫ Functor.currying.counitIso.app T.tensor.obj)
  let e := @transportPair Cᴹᵒᵖ M W W _ _ _ _ _ (rightAction T) t (slice T) (slice T)
    (𝟭 W) z (Functor.rightUnitor _)
  exact e.symm ≪≫ Functor.rightUnitor _ ≪≫ w

end CatLib.RelativeSequence.ExteriorRight
