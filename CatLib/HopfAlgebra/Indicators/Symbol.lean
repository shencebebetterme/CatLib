/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:35:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.Coordinates
public import CatLib.HopfAlgebra.QuantumDouble.CoproductDual

/-! # Multiplicativity and colinearity of matrix coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open QuantumDouble Coalgebra
variable (Z W : Center (FiniteModuleRep k H))
    (p : Z.1.V →ₗ[k] k) (q : W.1.V →ₗ[k] k)

theorem symbol_nat (f : Z ⟶ W) (z : Z.1.V) :
    symbol k H W q (f.f.hom.hom z) = symbol k H Z (q ∘ₗ f.f.hom.hom) z := by
  unfold symbol
  simp only [LinearMap.comp_apply, coaction_naturality]
  generalize coaction k H Z z = t
  induction t with
  | tmul => rfl
  | add _ _ hs ht => simp only [map_add, hs, ht]

theorem symbol_unit (x : k) :
    symbol k H (𝟙_ (Center (FiniteModuleRep k H))) LinearMap.id x = x • (1 : H) := by
  change TensorProduct.rid k H (LinearMap.id.lTensor H
    ((TensorProduct.rid k H).symm (TensorProduct.lid k H (x ⊗ₜ[k] (1 : H))))) = _
  simp

theorem symbol_tensor (r : (Z ⊗ W).1.V →ₗ[k] k)
    (e : ∀ (z : Z.1.V) (w : W.1.V), r (z ⊗ₜ[k] w) = p z * q w)
    (z : Z.1.V) (w : W.1.V) :
    symbol k H (Z ⊗ W) r (z ⊗ₜ[k] w) = symbol k H Z p z * symbol k H W q w := by
  unfold symbol
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [coaction_tensor]
  generalize coaction k H W w = t
  induction t with
  | add t s ht hs => simp only [map_add, TensorProduct.tmul_add, ht, hs, mul_add]
  | tmul b y =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, beta_regular_apply]
    generalize coaction k H Z z = s
    induction s with
    | add t s ht hs => simp only [map_add, TensorProduct.add_tmul, ht, hs, add_mul]
    | tmul a x =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.mulRight_apply,
        smul_mul_assoc, mul_smul_comm]
      change r (x ⊗ₜ[k] y) • (a * b) = _
      rw [e, mul_smul, smul_comm]

theorem symbol_counit (z : Z.1.V) : counit (R := k) (symbol k H Z p z) = p z := by
  conv => rhs; rw [← coaction_counit k H Z z]
  unfold symbol
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  generalize coaction k H Z z = t
  induction t with
  | tmul => simp [map_smul, mul_comm]
  | add _ _ hs ht => simp only [map_add, hs, ht]

theorem symbol_comul (z : Z.1.V) :
    comul (R := k) (symbol k H Z p z) =
      (symbol k H Z p).lTensor H (coaction k H Z z) := by
  let F := (TensorProduct.rid k H).toLinearMap ∘ₗ p.lTensor H
  have e := congrArg (F.lTensor H) (coaction_coassoc k H Z z)
  refine Eq.trans ?_ (e.trans ?_)
  · change comul (R := k) (F (coaction k H Z z)) = _
    generalize coaction k H Z z = t
    induction t with
    | add _ _ hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, F, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, map_smul]
      generalize comul (R := k) x = s
      induction s with
      | tmul => simp [TensorProduct.tmul_smul]
      | add _ _ hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht, smul_add]
  · generalize coaction k H Z z = t
    induction t with
    | tmul => rfl
    | add _ _ hs ht => simp only [map_add, hs, ht]

end CatLib.HopfIndicator
