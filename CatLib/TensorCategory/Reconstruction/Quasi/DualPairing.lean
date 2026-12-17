/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:45:15 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.DualFunctor
public import CatLib.TensorCategory.CoendReconstruction.AntipodePairing

/-! # The antipode and its perfect pairing for a quasi-fiber functor (EGNO §5.13)

The natural isomorphism ξ supplies the perfect pairing independently of
the structure maps of the quasi-fiber functor. Transporting the contravariant
action on dual fibers along ξ gives the antipode as an algebra antihomomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (F : C ⥤ ModuleCat.{w} k) (ξ : F ≅ quasiDual k F)

/-- EGNO p. 113, the unital antihomomorphism acting by ξ⁻¹ a* ξ. -/
def quasiAntipode : End F →ₐ[k] (End F)ᵐᵒᵖ :=
  (AlgEquiv.op (endAlgEquivOfIso k ξ.symm)).toAlgHom.comp (quasiDualEnd k F)

/-- Moving S(a) across the chosen identification gives the dual action of a. -/
theorem quasiAntipode_app (a : End F) (X : C) :
    (MulOpposite.unop (quasiAntipode k F ξ a)).asHom.app X ≫ ξ.hom.app X =
      ξ.hom.app X ≫ ModuleCat.ofHom (a.asHom.app (Xᘁ)).hom.dualMap := by
  change (ξ.hom.app X ≫ ModuleCat.ofHom (a.asHom.app (Xᘁ)).hom.dualMap ≫ ξ.inv.app X) ≫
    ξ.hom.app X = _
  simp
  exact Category.comp_id _

theorem quasiAntipode_apply (a : End F) (X : C) (x : F.obj X) (v : F.obj (Xᘁ)) :
    (show Module.Dual k (F.obj (Xᘁ)) from (ξ.hom.app X).hom
      (((quasiAntipode k F ξ a).unop.asHom.app X).hom x)) v =
    (show Module.Dual k (F.obj (Xᘁ)) from (ξ.hom.app X).hom x) ((a.asHom.app (Xᘁ)).hom v) :=
  congrArg (fun t : F.obj X ⟶ (quasiDual k F).obj X =>
    (show Module.Dual k (F.obj (Xᘁ)) from t.hom x) v) (quasiAntipode_app k F ξ a X)

variable [∀ X, FiniteDimensional k (F.obj X)]

/-- Viewing ξ on the other argument gives the right dual of the original fiber. -/
@[instance_reducible]
def quasiDualPairing (X : C) : ExactPairing (F.obj X) (F.obj (Xᘁ)) := by
  letI := MatrixCoefficient.vectorPairing (F.obj X)
  exact exactPairingCongrRight
    ((Module.evalEquiv k (F.obj (Xᘁ))).trans (ξ.app X).toLinearEquiv.dualMap).toModuleIso

theorem quasiDual_evaluation_apply (X : C) (v : F.obj (Xᘁ)) (x : F.obj X) :
    (quasiDualPairing k F ξ X).evaluation'.hom (v ⊗ₜ[k] x) =
      (show Module.Dual k (F.obj (Xᘁ)) from (ξ.hom.app X).hom x) v := rfl

/-- Dinaturality of the perfect pairing follows from naturality of ξ. -/
theorem quasiDual_evaluation_naturality {X Y : C} (f : X ⟶ Y) :
    F.map (fᘁ) ▷ F.obj X ≫ (quasiDualPairing k F ξ X).evaluation' =
    F.obj (Yᘁ) ◁ F.map f ≫ (quasiDualPairing k F ξ Y).evaluation' := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun y x => ?_
  exact congrArg (fun t : F.obj X ⟶ (quasiDual k F).obj Y =>
    (show Module.Dual k (F.obj (Yᘁ)) from t.hom x) y) (ξ.hom.naturality f).symm

/-- S(a) is the transpose of the action on the fiber of the dual. -/
theorem quasiAntipode_evaluation (a : End F) (X : C) :
    F.obj (Xᘁ) ◁ (MulOpposite.unop (quasiAntipode k F ξ a)).asHom.app X ≫
      (quasiDualPairing k F ξ X).evaluation' =
    a.asHom.app (Xᘁ) ▷ F.obj X ≫ (quasiDualPairing k F ξ X).evaluation' := by
  apply ModuleCat.hom_ext
  exact TensorProduct.ext' fun v x => quasiAntipode_apply k F ξ a X x v

end CatLib.FiberEnd
