/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:44:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
public import CatLib.TensorCategory.Reconstruction.Antipode
public import CatLib.TensorCategory.CoendReconstruction.Coefficients
public import Mathlib.LinearAlgebra.Coevaluation

/-! # Dual fibers and matrix coefficients (EGNO §5.4)

Every exact pairing gives two perfect pairings of fibers. These allow us
to transpose matrix coefficients without identifying the coend with its
double dual, which would require a finiteness hypothesis on the coend.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] [∀ X, FiniteDimensional k (F.obj X)]

/-- The usual contraction and copairing for a finite-dimensional vector space. -/
@[instance_reducible] def vectorPairing (V : ModuleCat.{u} k) [FiniteDimensional k V] :
    ExactPairing V (ModuleCat.of k (Dual k V)) where
  coevaluation' := ModuleCat.ofHom (coevaluation k V)
  evaluation' := ModuleCat.ofHom (contractLeft k V)
  coevaluation_evaluation' := ModuleCat.hom_ext (contractLeft_assoc_coevaluation k V)
  evaluation_coevaluation' := ModuleCat.hom_ext (contractLeft_assoc_coevaluation' k V)

section Exact
variable (X Y : C) [ExactPairing X Y]

/-- Identify the fiber of the dual with the linear dual of the fiber. -/
def fiberForm : F.obj Y ≃ₗ[k] Dual k (F.obj X) :=
  (rightDualIso (mapExactPairing F X Y) (vectorPairing (F.obj X))).toLinearEquiv

/-- The same perfect pairing viewed from the other argument. -/
def fiberFormFlip : F.obj X ≃ₗ[k] Dual k (F.obj Y) :=
  (Module.evalEquiv k (F.obj X)).trans (fiberForm F X Y).dualMap

theorem fiberFormFlip_apply (x : F.obj X) (y : F.obj Y) :
    fiberFormFlip F X Y x y = fiberForm F X Y y x := rfl

theorem fiberForm_apply (y : F.obj Y) (x : F.obj X) :
    fiberForm F X Y y x = (mapExactPairing F X Y).evaluation'.hom (y ⊗ₜ[k] x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (rightDualIso_evaluation
    (mapExactPairing F X Y) (vectorPairing (F.obj X)))) (y ⊗ₜ[k] x)

theorem fiberForm_eval (y : F.obj Y) (x : F.obj X) :
    fiberForm F X Y y x =
      (η F).hom ((F.map (ε_ X Y)).hom ((μ F Y X).hom (y ⊗ₜ[k] x))) :=
  fiberForm_apply F X Y y x

/-- Transport of the cup identifies it with the usual coevaluation tensor. -/
theorem fiberForm_coevaluation :
    TensorProduct.map LinearMap.id (fiberForm F X Y).toLinearMap
        ((mapExactPairing F X Y).coevaluation'.hom (1 : k)) = coevaluation k (F.obj X) 1 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (rightDualIso_coevaluation
    (mapExactPairing F X Y) (vectorPairing (F.obj X)))) (1 : k)

end Exact

/-- Moving a morphism across a cap also moves it across the pairing of fibers. -/
theorem fiberForm_natural {X Y X' Y' : C} [ExactPairing X Y] [ExactPairing X' Y']
    (f : X ⟶ X') (g : Y' ⟶ Y) (h : g ▷ X ≫ ε_ X Y = Y' ◁ f ≫ ε_ X' Y')
    (y : F.obj Y') (x : F.obj X) :
    fiberForm F X Y ((F.map g).hom y) x = fiberForm F X' Y' y ((F.map f).hom x) := by
  have e : F.map g ▷ F.obj X ≫ (mapExactPairing F X Y).evaluation' =
      F.obj Y' ◁ F.map f ≫ (mapExactPairing F X' Y').evaluation' := by
    change F.map g ▷ F.obj X ≫ μ F Y X ≫ F.map (ε_ X Y) ≫ η F =
      F.obj Y' ◁ F.map f ≫ μ F Y' X' ≫ F.map (ε_ X' Y') ≫ η F
    rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc, h]
  rw [fiberForm_apply, fiberForm_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (y ⊗ₜ[k] x)

end CatLib.MatrixCoefficient
