/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:20:16 +08:00
-/
module

public import CatLib.Modular.WZW.LongestCrossing
public import CatLib.Modular.WZW.CartanConjugation

/-! # Normalization of the longest crossing at the tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

theorem vacuum_highest (t : DynkinType) (k : ℕ) :
    GradedHighest (Weight.vacuum t k).val (WeightModule.unit (t.quantumDatum k)) (1 : ℂ) := by
  let D := t.quantumDatum k
  refine ⟨unit_boundedHighest D, one_ne_zero (α := ℂ), ?_⟩
  have e := (WeightBasis.unit D).proj_basis 0 ()
  rw [ite_eq_left (show (WeightBasis.unit D).degree () = 0 from rfl),
    show (WeightBasis.unit D).basis () = (1 : ℂ) from Module.Basis.singleton_apply Unit ℂ ()] at e
  exact e

variable {t : DynkinType} {k : ℕ}

theorem longestSwap_unit (Y : t.TypeOneModules k) (v : ℂ ⊗[ℂ] Y.obj.obj.V) :
    longestSwap (X := WeightModule.unit (t.quantumDatum k))
      (WeightModule.HasIntegralWeights.unit _) Y.property v =
      (TensorProduct.rid ℂ Y.obj.obj.V).symm (TensorProduct.lid ℂ Y.obj.obj.V v) := by
  let h := WeightModule.HasIntegralWeights.unit (t.quantumDatum k)
  suffices e : (longestSwap h Y.property).toLinearMap =
      (TensorProduct.rid ℂ Y.obj.obj.V).symm.toLinearMap.comp
        (TensorProduct.lid ℂ Y.obj.obj.V).toLinearMap from LinearMap.congr_fun e v
  apply ((Module.Basis.singleton Unit ℂ).tensorProduct Y.obj.p.basis).ext
  rintro ⟨⟨⟩,j⟩
  have hj : Y.obj.p.proj (Y.obj.p.degree j) (Y.obj.p.basis j) = Y.obj.p.basis j := by simp
  rw [Module.Basis.tensorProduct_apply, Module.Basis.singleton_apply, LinearEquiv.coe_coe]
  refine (longestSwap_highest h Y.property (Weight.vacuum t k) (t.vacuum_highest k) hj).trans ?_
  rw [show (Weight.vacuum t k).degree = 0 from rfl, cartanPhase_zero_left, one_smul]
  change Y.obj.p.basis j ⊗ₜ[ℂ] (1 : ℂ) = (TensorProduct.rid ℂ Y.obj.obj.V).symm
    (TensorProduct.lid ℂ Y.obj.obj.V ((1 : ℂ) ⊗ₜ[ℂ] Y.obj.p.basis j))
  simp

theorem LongestAction.unit (h : t.LongestAction k) (Y : t.TypeOneModules k) :
    (h.crossing (𝟙_ (t.TypeOneModules k)) Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv := by
  apply (typeOne (t.quantumDatum k)).ι.map_injective
  apply WeightModule.hom_ext
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext (longestSwap_unit Y)

end CatLib.WZW.DynkinType
