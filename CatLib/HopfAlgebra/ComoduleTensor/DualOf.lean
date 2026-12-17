/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:52:35 +08:00
-/
module

public import CatLib.HopfAlgebra.CoradicalRadical
public import Mathlib.LinearAlgebra.Contraction

/-!
# Transposing right coactions (EGNO 5.3.8)

An anti-coalgebra map turns the transpose of a finite-dimensional right
coaction into a right coaction again. This construction applies to both
the antipode and its inverse and needs no finiteness of the coalgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightCoaction

open finiteRational Module WithConv
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H V : Type*} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    [AddCommGroup V] [Module k V]

omit [Coalgebra k H] in
/-- Pairing a contraction amounts to contracting the other factor first. -/
theorem apply_contract (f : Dual k H) (φ : Dual k V) (t : V ⊗[k] H) :
    φ (contract V f t) = f (TensorProduct.lid k H (φ.rTensor H t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul v a => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [FiniteDimensional k V] (ρ : RightCoaction k H V) (s : H →ₗ[k] H)

/-- The transpose coaction, viewed as a matrix of coefficients with entries in H. -/
def dualCoactMap : Dual k V →ₗ[k] Dual k V ⊗[k] H :=
  (dualTensorHomEquiv k V H).symm.toLinearMap.comp ({
    toFun := fun φ => s ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ ρ.coact
    map_add' := fun φ ψ => by
      simp [LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add]
    map_smul' := fun r φ => by
      simp [LinearMap.rTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul] } :
      Dual k V →ₗ[k] V →ₗ[k] H)

theorem dualCoactMap_eval (φ : Dual k V) (x : V) :
    TensorProduct.lid k H ((Dual.eval k V x).rTensor H (ρ.dualCoactMap s φ)) =
      s (TensorProduct.lid k H (φ.rTensor H (ρ.coact x))) := by
  have eq (t : Dual k V ⊗[k] H) :
      TensorProduct.lid k H ((Dual.eval k V x).rTensor H t) = dualTensorHomEquiv k V H t x := by
    induction t using TensorProduct.inductionOn with
    | tmul f a => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  rw [eq]
  exact LinearMap.congr_fun ((dualTensorHomEquiv k V H).apply_symm_apply
    (s ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ ρ.coact)) x

theorem contract_dualCoactMap (f : Dual k H) (φ : Dual k V) (x : V) :
    contract (Dual k V) f (ρ.dualCoactMap s φ) x = φ (contract V (f ∘ₗ s) (ρ.coact x)) := by
  change Dual.eval k V x (contract (Dual k V) f (ρ.dualCoactMap s φ)) = _
  rw [apply_contract, dualCoactMap_eval, apply_contract]
  rfl

variable (hs : ∀ a, Coalgebra.comul (R := k) (s a) =
    TensorProduct.map s s (TensorProduct.comm k H H (Coalgebra.comul (R := k) a)))
    (hc : ∀ a, Coalgebra.counit (R := k) (s a) = Coalgebra.counit (R := k) a)

include hs in
/-- Precomposition with an anti-coalgebra map reverses convolution. -/
theorem convMul_comp_reverse (f g : Dual k H) :
    (toConv f * toConv g).ofConv ∘ₗ s = (toConv (g ∘ₗ s) * toConv (f ∘ₗ s)).ofConv := by
  apply LinearMap.ext
  intro a
  change LinearMap.mul' k k (TensorProduct.map f g (Coalgebra.comul (R := k) (s a))) =
    LinearMap.mul' k k (TensorProduct.map (g ∘ₗ s) (f ∘ₗ s) (Coalgebra.comul (R := k) a))
  rw [hs]
  generalize Coalgebra.comul (R := k) a = t
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [mul_comm]
  | add t u ht hu => simp only [map_add, ht, hu]

/-- The right coaction on the dual vector space twisted by an anti-coalgebra map. -/
def dualOf : RightCoaction k H (Dual k V) where
  coact := ρ.dualCoactMap s
  coassoc := by
    apply LinearMap.ext
    intro φ
    apply (TensorProduct.assoc k (Dual k V) H H).symm.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    apply contract_ext (k := k) (V := Dual k V ⊗[k] H) (C := H)
    intro g
    apply contract_ext (k := k) (V := Dual k V) (C := H)
    intro f
    rw [contract_rTensor, convolution_contract]
    apply LinearMap.ext
    intro x
    rw [contract_dualCoactMap, contract_dualCoactMap, contract_dualCoactMap,
      convMul_comp_reverse s hs]
    let := ρ.dualModule
    exact congrArg φ (mul_smul (toConv (g ∘ₗ s)) (toConv (f ∘ₗ s)) x).symm
  counit := by
    apply LinearMap.ext
    intro φ
    apply (TensorProduct.rid k (Dual k V)).injective
    change contract _ (Coalgebra.counit (R := k)) (ρ.dualCoactMap s φ) =
      TensorProduct.rid k _ (φ ⊗ₜ[k] (1 : k))
    rw [TensorProduct.rid_tmul, one_smul]
    apply LinearMap.ext
    intro x
    rw [contract_dualCoactMap, show Coalgebra.counit (R := k) ∘ₗ s =
      Coalgebra.counit (R := k) from LinearMap.ext hc]
    let := ρ.dualModule
    exact congrArg φ (one_smul (WithConv (Dual k H)) x)

/-- EGNO 5.3.8, the coefficient of the dual at a functional and vector. -/
theorem dualOf_eval (φ : Dual k V) (x : V) :
    TensorProduct.lid k H ((Dual.eval k V x).rTensor H ((ρ.dualOf s hs hc).coact φ)) =
      s (TensorProduct.lid k H (φ.rTensor H (ρ.coact x))) := ρ.dualCoactMap_eval s φ x

theorem contract_dualOf (f : Dual k H) (φ : Dual k V) (x : V) :
    contract (Dual k V) f ((ρ.dualOf s hs hc).coact φ) x =
      φ (contract V (f ∘ₗ s) (ρ.coact x)) :=
  ρ.contract_dualCoactMap s f φ x

end CatLib.RightCoaction
