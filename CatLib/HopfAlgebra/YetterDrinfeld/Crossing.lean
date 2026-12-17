/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:35:34 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.ReconstructTensor
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # Crossing a comodule past a module (EGNO §7.15)

A right comodule and a left action determine a linear crossing. The two
antipode identities give inverse maps, without any dimension restriction
on the Hopf algebra or the module, and without inverting its antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld
open CategoryTheory MonoidalCategory FiniteRightComodule Coalgebra HopfAlgebra
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H]
    {V : Type u} [AddCommGroup V] [Module k V]

section Bialgebra
variable [Bialgebra k H] (ρ : H →ₐ[k] Module.End k V) (X : FiniteRightComodule k H)

/-- Apply a linear endomorphism of the coefficient space, then act on the
module vector without interchanging the tensor factors. -/
def actOnSecond (s : H →ₗ[k] H) : Module.End k (X.obj ⊗[k] V) :=
  (TensorProduct.lift (ρ.toLinearMap ∘ₗ s)).lTensor X.obj ∘ₗ
    (TensorProduct.assoc k X.obj H V).toLinearMap ∘ₗ X.coaction.coact.rTensor V

theorem actOnSecond_tmul (s : H →ₗ[k] H) (x : X.obj) (z : V) :
    actOnSecond k H ρ X s (x ⊗ₜ[k] z) =
      ((LinearMap.applyₗ (R := k) z ∘ₗ ρ.toLinearMap ∘ₗ s).lTensor X.obj)
        (X.coaction.coact x) := by
  rw [actOnSecond, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  generalize X.coaction.coact x = t
  induction t with
  | tmul a b => rfl
  | add t u ht hu => simp only [TensorProduct.add_tmul, map_add, ht, hu]

/-- A convolution cancellation of coefficients becomes a cancellation
of operators, by the coaction equations. -/
theorem actOnSecond_cancel (s t : H →ₗ[k] H)
    (h : LinearMap.mul' k H ∘ₗ TensorProduct.map s t ∘ₗ comul =
      Algebra.linearMap k H ∘ₗ counit) :
    actOnSecond k H ρ X s ∘ₗ actOnSecond k H ρ X t = LinearMap.id := by
  refine TensorProduct.ext' fun x z => ?_
  let eval := LinearMap.applyₗ (R := k) z ∘ₗ ρ.toLinearMap
  let m := eval ∘ₗ LinearMap.mul' k H ∘ₗ TensorProduct.map s t
  have step (p : X.obj ⊗[k] H) :
      actOnSecond k H ρ X s ((eval ∘ₗ t).lTensor X.obj p) =
        m.lTensor X.obj (TensorProduct.assoc k X.obj H H (X.coaction.coact.rTensor H p)) := by
    induction p with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul y b =>
      rw [LinearMap.lTensor_tmul, actOnSecond_tmul, LinearMap.rTensor_tmul]
      generalize X.coaction.coact y = q
      induction q with
      | add a c ha hc => simp only [map_add, TensorProduct.add_tmul, ha, hc]
      | tmul w a =>
        change w ⊗ₜ[k] (ρ (s a) (ρ (t b) z)) = w ⊗ₜ[k] (ρ (s a * t b) z)
        rw [map_mul]
        rfl
  rw [LinearMap.comp_apply, actOnSecond_tmul]
  change actOnSecond k H ρ X s ((eval ∘ₗ t).lTensor X.obj (X.coaction.coact x)) = x ⊗ₜ[k] z
  rw [step]
  have coassoc := LinearMap.congr_fun X.coaction.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at coassoc
  rw [coassoc, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have hm : m ∘ₗ comul = LinearMap.toSpanSingleton k V z ∘ₗ counit := by
    simp only [m, LinearMap.comp_assoc, h]
    refine LinearMap.ext fun a => ?_
    change ρ (algebraMap k H (counit (R := k) a)) z = counit (R := k) a • z
    rw [AlgHom.commutes]
    rfl
  rw [hm, LinearMap.lTensor_comp, LinearMap.comp_apply]
  have hc : (counit (R := k)).lTensor X.obj (X.coaction.coact x) = x ⊗ₜ[k] (1 : k) :=
    LinearMap.congr_fun X.coaction.counit x
  rw [hc, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul]

/-- EGNO's crossing `γ(x ⊗ z) = ρ(x₁)z ⊗ x₀` for a right comodule. -/
def crossing : X.obj ⊗[k] V →ₗ[k] V ⊗[k] X.obj :=
  (TensorProduct.comm k X.obj V).toLinearMap ∘ₗ actOnSecond k H ρ X LinearMap.id

@[simp] theorem crossing_tmul (x : X.obj) (z : V) :
    crossing k H ρ X (x ⊗ₜ[k] z) = actionTensor k H ρ.toLinearMap z (X.coaction.coact x) := by
  rw [crossing, LinearMap.comp_apply, actOnSecond_tmul]
  generalize X.coaction.coact x = t
  induction t with
  | tmul a b => rfl
  | add t u ht hu => simp only [map_add, ht, hu]

/-- Naturality in the comodule follows from the intertwining equation. -/
theorem crossing_naturality {X Y : FiniteRightComodule k H} (f : X ⟶ Y)
    (x : X.obj) (z : V) :
    crossing k H ρ Y (linear f x ⊗ₜ[k] z) =
      (linear f).lTensor V (crossing k H ρ X (x ⊗ₜ[k] z)) := by
  rw [crossing_tmul, crossing_tmul, ← map_coact]
  generalize X.coaction.coact x = t
  induction t with
  | tmul a b => rfl
  | add t u ht hu => simp only [map_add, ht, hu]

/-- The crossing with a tensor product moves past the right-hand factor first. -/
theorem crossing_tensor (Y : FiniteRightComodule k H) (x : X.obj) (y : Y.obj) (z : V) :
    crossing k H ρ (X ⊗ Y) ((tensorEquiv X Y).symm (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      (tensorEquiv X Y).symm.toLinearMap.lTensor V
        (TensorProduct.assoc k V X.obj Y.obj
          ((crossing k H ρ X).rTensor Y.obj
            ((TensorProduct.assoc k X.obj V Y.obj).symm
              (x ⊗ₜ[k] crossing k H ρ Y (y ⊗ₜ[k] z))))) := by
  rw [crossing_tmul, crossing_tmul]
  change actionTensor k H ρ.toLinearMap z
    ((tensor X Y).coaction.coact ((tensorEquiv X Y).symm (x ⊗ₜ[k] y))) = _
  rw [tensor_coact]
  generalize Y.coaction.coact y = t
  induction t with
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | tmul w b =>
    rw [actionTensor_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, crossing_tmul]
    generalize X.coaction.coact x = s
    induction s with
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hs, ht]
    | tmul u a =>
      rw [RightCoaction.combine_tmul, LinearMap.rTensor_tmul, actionTensor_tmul,
        actionTensor_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, map_mul]
      rfl

end Bialgebra

section Hopf
variable [HopfAlgebra k H] (ρ : H →ₐ[k] Module.End k V) (X : FiniteRightComodule k H)

/-- The reverse crossing uses the antipode of the coefficient coalgebra. -/
def crossingInv : V ⊗[k] X.obj →ₗ[k] X.obj ⊗[k] V :=
  actOnSecond k H ρ X (antipode k) ∘ₗ (TensorProduct.comm k V X.obj).toLinearMap

@[simp] theorem crossingInv_tmul (z : V) (x : X.obj) :
    crossingInv k H ρ X (z ⊗ₜ[k] x) =
      (LinearMap.applyₗ (R := k) z ∘ₗ ρ.toLinearMap ∘ₗ antipode k).lTensor X.obj
        (X.coaction.coact x) :=
  actOnSecond_tmul k H ρ X (antipode k) x z

/-- The crossing is invertible without any hypothesis of bijectivity on the antipode. -/
def crossingEquiv : X.obj ⊗[k] V ≃ₗ[k] V ⊗[k] X.obj :=
  LinearEquiv.ofLinearMap (crossing k H ρ X) (crossingInv k H ρ X) (by
    have e := actOnSecond_cancel k H ρ X LinearMap.id (antipode k)
      (mul_antipode_lTensor_comul (R := k))
    rw [crossing, crossingInv, LinearMap.comp_assoc, ← LinearMap.comp_assoc
      (TensorProduct.comm k V X.obj).toLinearMap, e, LinearMap.id_comp,
      TensorProduct.comm_comp_comm])
    (by
      rw [crossing, crossingInv, LinearMap.comp_assoc, TensorProduct.comm_comp_comm_assoc]
      exact actOnSecond_cancel k H ρ X _ _ (mul_antipode_rTensor_comul (R := k)))

@[simp] theorem crossingEquiv_apply (t : X.obj ⊗[k] V) :
    crossingEquiv k H ρ X t = crossing k H ρ X t := rfl

@[simp] theorem crossingEquiv_symm_apply (t : V ⊗[k] X.obj) :
    (crossingEquiv k H ρ X).symm t = crossingInv k H ρ X t := rfl

end Hopf
end CatLib.YetterDrinfeld
