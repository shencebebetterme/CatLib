/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:55:27 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Bidual
public import CatLib.HopfAlgebra.ComoduleTensor.Dual
public import CatLib.HopfAlgebra.ComoduleTensor.InverseAntipode

/-!
# The inverse antipode dual of a right comodule

The inverse to transposition by the antipode is transposition by its inverse.
The bidual isomorphism uses ordinary evaluation on each vector and functional.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule

open CategoryTheory RightCoaction HopfAlgebra
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (h : HasBijectiveAntipode k H) (X : FiniteRightComodule k H)

/-- EGNO's right dual uses the inverse antipode on the matrix coefficients. -/
def inverseDual : FiniteRightComodule k H :=
  dualOf X h.inverse.toLinearMap h.comul_inverse h.counit_inverse

/-- Identification of the inverse-antipode dual with the vector-space dual. -/
def inverseDualEquiv : (inverseDual h X).obj ≃ₗ[k] Module.Dual k X.obj :=
  dualOfEquiv X h.inverse.toLinearMap h.comul_inverse h.counit_inverse

theorem inverseDualEquiv_colinear :
    IsColinear (inverseDual h X).coaction
      (X.coaction.dualOf h.inverse.toLinearMap h.comul_inverse h.counit_inverse)
      (inverseDualEquiv h X).toLinearMap :=
  dualOfEquiv_colinear X h.inverse.toLinearMap h.comul_inverse h.counit_inverse

/-- The analogue of EGNO 5.3.8 for the inverse antipode. -/
theorem inverseDual_coefficient (φ : (inverseDual h X).obj) (x : X.obj) :
    TensorProduct.lid k H
        (((Module.Dual.eval k X.obj x).comp (inverseDualEquiv h X).toLinearMap).rTensor H
          ((inverseDual h X).coaction.coact φ)) =
      h.inverse (TensorProduct.lid k H
        ((inverseDualEquiv h X φ).rTensor H (X.coaction.coact x))) := by
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, inverseDualEquiv_colinear h X φ]
  exact X.coaction.dualOf_eval h.inverse.toLinearMap h.comul_inverse h.counit_inverse _ x

/-- The bidual identification before bundling the comodule morphism. -/
def bidualEquiv : X.obj ≃ₗ[k] (dual (inverseDual h X)).obj :=
  ((Module.evalEquiv k X.obj).trans (inverseDualEquiv h X).dualMap).trans
    (dualEquiv (inverseDual h X)).symm

theorem bidualEquiv_colinear :
    IsColinear X.coaction (dual (inverseDual h X)).coaction (bidualEquiv h X).toLinearMap :=
  (bidual_colinear (inverseDualEquiv h X) (inverseDualEquiv_colinear h X)
    (t := antipode k (A := H)) (s := h.inverse.toLinearMap)
    (ht := LinearMap.congr_fun (comul_antipode_reverse (k := k) (H := H)))
    (hd := counit_antipode) (fun a => h.antipode_inverse a)).trans (dualEquiv_colinear (inverseDual h X)).symm

/-- Applying the usual antipode dual to the inverse-antipode dual recovers
the original comodule, not merely its underlying vector space. -/
def bidualIso : X ≅ dual (inverseDual h X) := isoOfColinear (bidualEquiv_colinear h X)

theorem bidualIso_apply (x : X.obj) (φ : (inverseDual h X).obj) :
    dualEquiv (inverseDual h X) (linear (bidualIso h X).hom x) φ = inverseDualEquiv h X φ x := by
  change dualEquiv (inverseDual h X) ((dualEquiv (inverseDual h X)).symm _) φ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end CatLib.FiniteRightComodule
