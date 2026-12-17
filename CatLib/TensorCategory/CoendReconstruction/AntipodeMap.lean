/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:45:22 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.AntipodePairing

/-!
# Transposition on the coend (EGNO 5.4.1)

Transpose a coefficient along the transported exact pairing. Testing against
natural endomorphisms identifies this operation with the transpose of the
endomorphism antipode, and shows that it respects the coend relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits MonoidalCategory Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] [HasCoend (bifunctor F)]
    [∀ X, FiniteDimensional k (F.obj X)] [RightRigidCategory C]

local notation "E" => CategoryTheory.End F

/-- On coefficients at a fixed object the antipode interchanges the vector
and covector, using the pairing to interpret them in the dual fiber. -/
def transposeCoeff (X : C) : Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] Coend F :=
  (bilinear F (Xᘁ)).flip.compl₁₂ (fiberForm F X (Xᘁ)).symm.toLinearMap
    (fiberFormFlip F X (Xᘁ)).toLinearMap

theorem evaluate_transposeCoeff (a : E) (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    evaluate F a (transposeCoeff F X φ x) =
      evaluate F (FiberEnd.antipode k F a) (coeff F X φ x) := by
  obtain ⟨y, rfl⟩ := (fiberForm F X (Xᘁ)).surjective φ
  change evaluate F a (coeff F (Xᘁ) (fiberFormFlip F X (Xᘁ) x)
    ((fiberForm F X (Xᘁ)).symm (fiberForm F X (Xᘁ) y))) = _
  rw [LinearEquiv.symm_apply_apply, evaluate_coeff, evaluate_coeff, fiberFormFlip_apply,
    fiberForm_apply, fiberForm_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (FiberEnd.antipode_evaluation k F a X).symm) (y ⊗ₜ[k] x)

/-- The antipode of the coend. The source need only have EGNO left duals. -/
def antipode : Coend F →ₗ[k] Coend F :=
  liftCoeff F (transposeCoeff F) (by
    intro X Y f φ x
    apply evaluate_ext F
    intro a
    rw [evaluate_transposeCoeff, evaluate_transposeCoeff, relation])

theorem antipode_coeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    antipode F (coeff F X φ x) =
      coeff F (Xᘁ) (fiberFormFlip F X (Xᘁ) x) ((fiberForm F X (Xᘁ)).symm φ) :=
  liftCoeff_coeff F _ _ X φ x

/-- The antipode of the coend is dual to the antipode on endomorphisms. -/
theorem evaluate_antipode (a : E) (z : Coend F) :
    evaluate F a (antipode F z) = evaluate F (FiberEnd.antipode k F a) z := by
  suffices e : (evaluate F a).comp (antipode F) = evaluate F (FiberEnd.antipode k F a) from
    LinearMap.congr_fun e z
  apply linear_ext F
  intro X φ x
  rw [LinearMap.comp_apply, antipode_coeff]
  exact evaluate_transposeCoeff F a X φ x

/-- The transposition formula holds for any choice of the dual object. -/
theorem antipode_coeff_pair (X Y : C) [p : ExactPairing X Y] (y : F.obj Y) (x : F.obj X) :
    antipode F (coeff F X (fiberForm F X Y y) x) = coeff F Y (fiberFormFlip F X Y x) y := by
  let i := rightDualIso p (RightRigidCategory.rightDual X).exact
  have eq (v : F.obj Y) (w : F.obj X) :
      fiberForm F X (Xᘁ) ((F.map i.hom).hom v) w = fiberForm F X Y v w := by
    have e := fiberForm_natural F (X := X) (Y := (Xᘁ : C)) (X' := X) (Y' := Y)
      (𝟙 X) i.hom (by
        simpa [i] using! rightDualIso_evaluation p (RightRigidCategory.rightDual X).exact) v w
    rw [F.map_id] at e
    exact e
  have e₁ : fiberForm F X Y y = fiberForm F X (Xᘁ) ((F.map i.hom).hom y) :=
    LinearMap.ext fun w => (eq y w).symm
  have e₂ : fiberFormFlip F X Y x =
      (F.map i.hom).hom.dualMap (fiberFormFlip F X (Xᘁ) x) :=
    LinearMap.ext fun v => (eq v x).symm
  rw [antipode_coeff, e₁, e₂, LinearEquiv.symm_apply_apply, relation]

end CatLib.MatrixCoefficient
