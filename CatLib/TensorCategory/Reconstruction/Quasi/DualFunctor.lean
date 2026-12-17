/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:44:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence
public import CatLib.TensorCategory.FiberFunctor
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The dual of a quasi-fiber functor (EGNO §5.13)

The functor sends X to the ordinary linear dual of the fiber of Xᘁ.
Here and below Xᘁ is Mathlib's right dual, EGNO's left dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (F : C ⥤ ModuleCat.{w} k)

/-- Dualize first in the source, then in vector spaces. -/
def quasiDual : C ⥤ ModuleCat.{w} k where
  obj X := ModuleCat.of k (Module.Dual k (F.obj (Xᘁ)))
  map f := ModuleCat.ofHom (F.map (fᘁ)).hom.dualMap
  map_id X := by simp
  map_comp f g := by
    rw [comp_rightAdjointMate, F.map_comp]
    rfl

theorem quasiDual_map_apply {X Y : C} (f : X ⟶ Y)
    (φ : Module.Dual k (F.obj (Xᘁ))) (y : F.obj (Yᘁ)) :
    (show Module.Dual k (F.obj (Yᘁ)) from ((quasiDual k F).map f).hom φ) y =
      φ ((F.map (fᘁ)).hom y) := rfl

/-- An endomorphism of F acts contravariantly on its dual fibers. -/
def quasiDualEnd : End F →ₐ[k] (End (quasiDual k F))ᵐᵒᵖ where
  toFun a := MulOpposite.op (End.of {
    app := fun X => ModuleCat.ofHom (a.asHom.app (Xᘁ)).hom.dualMap
    naturality := fun X Y f => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun φ => LinearMap.ext fun y => ?_
      exact congrArg (fun t : F.obj (Yᘁ) ⟶ F.obj (Xᘁ) =>
        (show Module.Dual k (F.obj (Xᘁ)) from φ) (t.hom y)) (a.asHom.naturality (fᘁ)).symm })
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := by
    apply MulOpposite.unop_injective
    refine End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext ?_))
    refine LinearMap.ext fun φ => LinearMap.ext fun y => ?_
    exact map_zero (show Module.Dual k (F.obj (Xᘁ)) from φ)
  map_add' a b := by
    apply MulOpposite.unop_injective
    refine End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext ?_))
    refine LinearMap.ext fun φ => LinearMap.ext fun y => ?_
    exact map_add (show Module.Dual k (F.obj (Xᘁ)) from φ)
      ((a.asHom.app (Xᘁ)).hom y) ((b.asHom.app (Xᘁ)).hom y)
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    apply MulOpposite.unop_injective
    refine End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext ?_))
    refine LinearMap.ext fun φ => LinearMap.ext fun y => ?_
    exact map_smul (show Module.Dual k (F.obj (Xᘁ)) from φ) r y

end CatLib.FiberEnd
