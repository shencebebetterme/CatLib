/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:19:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.GammaAction

/-!
# EGNO's crossing and the canonical tensor (§7.14)

For any representation `X`, the canonical tensor acts on `X ⊗ Z`. Swapping
the outputs gives EGNO's γ, while swapping the inputs and acting by its
inverse gives Mathlib's β. This recovers the usual formula for the dual
operator by contracting γ on the regular representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open CategoryTheory MonoidalCategory Module WithConv FiniteModuleRep Coalgebra HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (Z : Center (FiniteModuleRep k H))
local notation "L" => regular k H
local notation "D" => WithConv (Dual k H)

/-- The external tensor product of the actions on the two factors. -/
def canonicalAction (X : FiniteModuleRep k H) :
    H ⊗[k] D →ₐ[k] Module.End k (X.V ⊗[k] Z.1.V) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map X.ρ (dualAction k H Z))

@[simp] theorem canonicalAction_tmul (X : FiniteModuleRep k H) (a : H) (φ : D)
    (x : X.V) (z : Z.1.V) :
    canonicalAction k H Z X (a ⊗ₜ[k] φ) (x ⊗ₜ[k] z) =
      X.ρ a x ⊗ₜ[k] dualOperator k H Z φ z := rfl

/-- Undoing the inverse antipode in the definition of the dual operator. -/
theorem dualOperator_inverse (φ : D) (z : Z.1.V) :
    dualOperator k H Z ((dualCopAntipode k H).symm φ) z =
      contract k H Z.1.V φ.ofConv (coaction k H Z z) := by
  rw [dualOperator, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]

omit [FiniteDimensional k H] in
/-- Expand an arbitrary coaction value in any basis of the first factor. -/
private theorem expand (X : FiniteModuleRep k H) (x : X.V) {ι : Type*} [Fintype ι]
    (b : Basis ι k H) (t : H ⊗[k] Z.1.V) :
    TensorProduct.map (X.eval x) LinearMap.id t =
      ∑ i, X.ρ (b i) x ⊗ₜ[k] contract k H Z.1.V (b.coord i) t := by
  induction t with
  | add p q hp hq =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hp, hq]
  | tmul a w =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    have e := congrArg (fun c => X.eval x c ⊗ₜ[k] w) (b.sum_repr a)
    simpa only [map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.smul_tmul,
      FiniteModuleRep.eval_apply, contract_tmul, Basis.coord_apply] using e.symm

/-- Mathlib's half-braiding is given by the inverse canonical tensor after swapping inputs. -/
theorem beta_eq_canonical_inv (X : FiniteModuleRep k H) (z : Z.1.V) (x : X.V) :
    (Z.2.β X).hom.hom.hom (z ⊗ₜ[k] x) =
      canonicalAction k H Z X (canonical k H).inv (x ⊗ₜ[k] z) := by
  let b := Module.finBasis k H
  rw [beta_apply, canonical_inv_right, canonical_eq_sum k H b, map_sum, map_sum, LinearMap.sum_apply]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    canonicalAction_tmul, dualOperator_inverse]
  exact expand k H Z X x b _

/-- EGNO's γ is the action of the canonical tensor followed by the swap. -/
theorem gamma_apply (X : FiniteModuleRep k H) (x : X.V) (z : Z.1.V) :
    (Z.2.β X).inv.hom.hom (x ⊗ₜ[k] z) =
      TensorProduct.comm k X.V Z.1.V (canonicalAction k H Z X (canonical k H).val (x ⊗ₜ[k] z)) := by
  let β : Z.1.V ⊗[k] X.V →ₗ[k] X.V ⊗[k] Z.1.V := (Z.2.β X).hom.hom.hom
  let γ : X.V ⊗[k] Z.1.V →ₗ[k] Z.1.V ⊗[k] X.V := (Z.2.β X).inv.hom.hom
  let A := canonicalAction k H Z X
  have inv (w : Z.1.V ⊗[k] X.V) : γ (β w) = w :=
    congrArg (fun g : Z.1 ⊗ X ⟶ Z.1 ⊗ X => g.hom.hom w) (Z.2.β X).hom_inv_id
  have e (t : X.V ⊗[k] Z.1.V) : β (TensorProduct.comm k X.V Z.1.V t) =
      A (canonical k H).inv t := by
    induction t with
    | tmul a b => exact beta_eq_canonical_inv k H Z X b a
    | add p q hp hq => simp only [map_add, hp, hq]
  change γ _ = _
  refine Eq.trans ?_ (inv (TensorProduct.comm k X.V Z.1.V (A (canonical k H).val (x ⊗ₜ[k] z))))
  have h1 : A 1 = 1 := A.toRingHom.map_one'
  rw [e, ← Module.End.mul_apply, ← map_mul, Units.inv_val, h1]
  rfl

/-- Contracting the canonical element on its first leg gives back the functional. -/
theorem contract_canonical (φ : D) :
    contract k H D φ.ofConv (canonical k H).val = φ := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  have eq (t : H ⊗[k] D) :
      (contract k H D φ.ofConv t).ofConv x = φ.ofConv (QuantumDouble.eval k H x t) := by
    induction t with
    | tmul a ψ => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ofConv_add, LinearMap.add_apply, ha, hb]
  rw [eq, eval_canonical]

/-- EGNO's original contraction formula for the action of the dual algebra. -/
theorem dualOperator_eq_gamma (φ : D) (z : Z.1.V) :
    dualOperator k H Z φ z = contract k H Z.1.V φ.ofConv
      (TensorProduct.comm k Z.1.V H ((Z.2.β L).inv.hom.hom ((1 : H) ⊗ₜ[k] z))) := by
  have eq (t : H ⊗[k] D) :
      contract k H Z.1.V φ.ofConv (canonicalAction k H Z L t ((1 : H) ⊗ₜ[k] z)) =
        dualOperatorLinear k H Z (contract k H D φ.ofConv t) z := by
    induction t with
    | tmul a ψ =>
      rw [canonicalAction_tmul, regular_ρ_apply, mul_one, contract_tmul, contract_tmul, map_smul,
        LinearMap.smul_apply]
      rfl
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  rw [gamma_apply]
  change _ = contract k H Z.1.V φ.ofConv ((TensorProduct.comm k H Z.1.V).symm
    (TensorProduct.comm k H Z.1.V (canonicalAction k H Z L (canonical k H).val ((1 : H) ⊗ₜ[k] z))))
  rw [LinearEquiv.symm_apply_apply, eq, contract_canonical]
  rfl

end CatLib.QuantumDouble
