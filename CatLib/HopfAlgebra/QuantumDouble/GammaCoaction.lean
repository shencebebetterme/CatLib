/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:15:47 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Coefficients
public import CatLib.TensorCategory.Center.EndHalfBraiding

/-! # The half-braiding of a central representation as a coaction

Naturality at the orbit map of a vector determines the entire crossing from
its value at the unit of the regular module. Its hexagon and unit equations
then become precisely coassociativity and counitality.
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

/-- Recover the half-braiding on an arbitrary vector via the orbit map. -/
theorem beta_apply (X : FiniteModuleRep k H) (z : Z.1.V) (x : X.V) :
    (Z.2.β X).hom.hom.hom (z ⊗ₜ[k] x) =
      TensorProduct.map (X.eval x) LinearMap.id (coaction k H Z z) := by
  let f := (regularHomEquiv k H X).symm x
  have h := congrArg (fun g : Z.1 ⊗ L ⟶ X ⊗ Z.1 => g.hom.hom (z ⊗ₜ[k] (1 : H)))
    (Z.2.naturality f)
  change (Z.2.β X).hom.hom.hom (z ⊗ₜ[k] X.ρ 1 x) = _ at h
  rw [map_one] at h
  exact h

/-- The orbit map of a vector in the regular representation is right multiplication. -/
theorem beta_regular_apply (z : Z.1.V) (h : H) :
    (Z.2.β L).hom.hom.hom (z ⊗ₜ[k] h) =
      TensorProduct.map (LinearMap.mulRight k h) LinearMap.id (coaction k H Z z) :=
  beta_apply k H Z L z h

/-- The orbit of the free generator of the tensor product is its coproduct. -/
private theorem eval_regular_tensor :
    (tensor L L).eval ((1 : H) ⊗ₜ[k] (1 : H)) = comul (R := k) (A := H) := by
  have e : (regular k H).eval (1 : H) = (LinearMap.id : H →ₗ[k] H) :=
    LinearMap.ext fun x => mul_one (x : H)
  rw [eval_tensor, e]
  simp

/-- The hexagon for two copies of the regular module gives the coaction equation. -/
theorem coaction_coassoc (z : Z.1.V) :
    TensorProduct.assoc k H H Z.1.V
      ((comul (R := k) (A := H)).rTensor Z.1.V (coaction k H Z z)) =
      (coaction k H Z).lTensor H (coaction k H Z z) := by
  have h := (beta_apply k H Z (tensor L L) z ((1 : H) ⊗ₜ[k] (1 : H))).symm.trans
    (congrArg (fun g : Z.1 ⊗ (L ⊗ L) ⟶ (L ⊗ L) ⊗ Z.1 =>
      g.hom.hom (z ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : H)))) (Z.2.monoidal L L))
  rw [eval_regular_tensor] at h
  let β : Z.1.V ⊗[k] H →ₗ[k] H ⊗[k] Z.1.V := (Z.2.β L).hom.hom.hom
  change (comul (R := k) (A := H)).rTensor Z.1.V (coaction k H Z z) =
    (TensorProduct.assoc k H H Z.1.V).symm
      (β.lTensor H (TensorProduct.assoc k H Z.1.V H (coaction k H Z z ⊗ₜ[k] (1 : H)))) at h
  rw [h, LinearEquiv.apply_symm_apply]
  generalize coaction k H Z z = t
  induction t with
  | tmul a w => rfl
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

/-- The unit constraint for the half-braiding is the coaction counit law. -/
theorem coaction_counit (z : Z.1.V) :
    contract k H Z.1.V (counit (R := k)) (coaction k H Z z) = z := by
  have e : (unit k H).eval (1 : k) = (counit (R := k) (A := H)) :=
    LinearMap.ext fun x => mul_one (counit (R := k) x)
  have h := beta_apply k H Z (unit k H) z (1 : k)
  rw [e] at h
  change TensorProduct.lid k Z.1.V (TensorProduct.map (counit (R := k) (A := H))
    LinearMap.id (coaction k H Z z)) = _
  have u := congrArg (fun g : Z.1 ⊗ 𝟙_ _ ⟶ 𝟙_ _ ⊗ Z.1 =>
    g.hom.hom (z ⊗ₜ[k] (1 : k))) (FusionCenter.halfBraiding_unit Z)
  change (Z.2.β (unit k H)).hom.hom.hom (z ⊗ₜ[k] (1 : k)) =
    (TensorProduct.lid k Z.1.V).symm (TensorProduct.rid k Z.1.V (z ⊗ₜ[k] (1 : k))) at u
  exact (congrArg (TensorProduct.lid k Z.1.V) (h.symm.trans u)).trans (by simp)

end CatLib.QuantumDouble
