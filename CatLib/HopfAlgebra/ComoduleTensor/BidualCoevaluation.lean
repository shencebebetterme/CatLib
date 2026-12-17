/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:57:16 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual
public import CatLib.TensorCategory.CoendReconstruction.AntipodePairing

/-! # Changing the presentation of the dual in a coevaluation tensor -/

@[expose] public section
noncomputable section
namespace CatLib

open Module
open scoped TensorProduct

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Coevaluation is independent of the presentation of a vector space. -/
theorem coevaluation_congr (e : V ≃ₗ[k] W) (r : k) :
    TensorProduct.map e.toLinearMap e.dualMap.symm.toLinearMap (coevaluation k V r) =
      coevaluation k W r := by
  suffices h : TensorProduct.map e.toLinearMap e.dualMap.symm.toLinearMap ∘ₗ
      coevaluation k V = coevaluation k W from LinearMap.congr_fun h r
  apply LinearMap.ext_ring
  apply (TensorProduct.comm k W (Dual k W)).injective
  apply (dualTensorHomEquiv k W W).injective
  apply LinearMap.ext
  intro w
  let B := Basis.ofVectorSpace k V
  let D := Basis.ofVectorSpace k W
  simp only [LinearMap.comp_apply, coevaluation_apply_one, map_sum, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.sum_apply, dualTensorHomEquiv_tmul]
  have h := congrArg e (B.sum_repr (e.symm w))
  rw [map_sum, LinearEquiv.apply_symm_apply] at h
  simp only [map_smul] at h
  exact h.trans (D.sum_repr w).symm

/-- Identify the first factor with a linear dual and the second with its
original space. The resulting cup is the usual coevaluation with factors exchanged. -/
theorem coevaluation_congr_dual (e : W ≃ₗ[k] Dual k V) (r : k) :
    TensorProduct.map e.toLinearMap
        ((Module.evalEquiv k V).trans e.dualMap).symm.toLinearMap (coevaluation k W r) =
      TensorProduct.comm k V (Dual k V) (coevaluation k V r) := by
  have h := LinearMap.congr_fun (FiniteModuleRep.coevaluation_dual (k := k) V) r
  rw [LinearMap.comp_apply, ← coevaluation_congr e r, TensorProduct.map_map] at h
  exact h

open CategoryTheory MatrixCoefficient
universe u

/-- For a transported pairing, once the cap is identified with evaluation,
the cup must be the reversed ordinary coevaluation. -/
theorem coevaluation_of_pairing {K : Type u} [Field K]
    {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} K) [F.Monoidal] [∀ X, FiniteDimensional K (F.obj X)]
    (X Y : C) [ExactPairing X Y] (e : F.obj X ≃ₗ[K] Dual K (F.obj Y))
    (h : ∀ (y : F.obj Y) (x : F.obj X),
      (mapExactPairing F X Y).evaluation'.hom (y ⊗ₜ[K] x) = e x y) :
    TensorProduct.map e.toLinearMap LinearMap.id
        ((mapExactPairing F X Y).coevaluation'.hom (1 : K)) =
      TensorProduct.comm K (F.obj Y) (Dual K (F.obj Y)) (coevaluation K (F.obj Y) 1) := by
  let b := (Module.evalEquiv K (F.obj Y)).trans e.dualMap
  have hb : fiberForm F X Y = b := by
    apply LinearEquiv.ext
    intro y
    exact LinearMap.ext fun x => (fiberForm_apply F X Y y x).trans (h y x)
  have he := coevaluation_congr_dual e 1
  rw [← fiberForm_coevaluation F X Y, hb, TensorProduct.map_map] at he
  have hi : b.symm.toLinearMap ∘ₗ b.toLinearMap = LinearMap.id := b.symm_comp
  change TensorProduct.map (e.toLinearMap ∘ₗ LinearMap.id) (b.symm.toLinearMap ∘ₗ b.toLinearMap)
    _ = _ at he
  rw [hi, LinearMap.comp_id] at he
  exact he

end CatLib
