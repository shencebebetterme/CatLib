/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:33:31 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.ReconstructTensor
public import CatLib.TensorCategory.Center.EndHalfBraiding
public import CatLib.TensorCategory.CoendReconstruction.Coefficients

/-! # Unit and tensor formulas for inverse half-braidings

Work with the unbundled tensor of vector spaces. The comparison maps
`tensorEquiv` make explicit the transport to and from bundled comodules.
Contracting the two legs of the hexagon then yields composition of the
two contracted crossings in the order prescribed by EGNO §7.15.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open CategoryTheory MonoidalCategory FiniteRightComodule MatrixCoefficient
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H] (Z : Center (FiniteRightComodule k H))

local notation "C" => FiniteRightComodule k H
local notation "U" => FiniteRightComodule.forget k H

/-- Crossing with the unit comodule simply exchanges the two vectors. -/
theorem gamma_unit (z : Z.1.obj) :
    gamma k H Z (unit k H) ((unitEquiv k H).symm 1 ⊗ₜ[k] z) =
      z ⊗ₜ[k] (unitEquiv k H).symm 1 := by
  have e : Z.2.β (𝟙_ C) = ρ_ Z.1 ≪≫ (λ_ Z.1).symm :=
    Iso.ext (FusionCenter.halfBraiding_unit Z)
  change tensorEquiv Z.1 (𝟙_ C) (linear (Z.2.β (𝟙_ C)).inv
    ((tensorEquiv (𝟙_ C) Z.1).symm ((unitEquiv k H).symm 1 ⊗ₜ[k] z))) = _
  rw [e]
  exact congrArg (fun f : Z.1 ⊗ 𝟙_ C ⟶ Z.1 ⊗ 𝟙_ C =>
    tensorEquiv Z.1 (𝟙_ C) (linear f ((tensorEquiv Z.1 (𝟙_ C)).symm
      (z ⊗ₜ[k] (unitEquiv k H).symm 1)))) (ρ_ Z.1).hom_inv_id

/-- The inverse half-braiding first moves past the right-hand object. -/
theorem gamma_hexagon (X Y : C) :
    (Z.2.β (X ⊗ Y)).inv =
      (α_ X Y Z.1).hom ≫ X ◁ (Z.2.β Y).inv ≫ (α_ X Z.1 Y).inv ≫
        (Z.2.β X).inv ▷ Y ≫ (α_ Z.1 X Y).hom := by
  have e : Z.2.β (X ⊗ Y) = (α_ Z.1 X Y).symm ≪≫ whiskerRightIso (Z.2.β X) Y ≪≫
      α_ X Z.1 Y ≪≫ whiskerLeftIso X (Z.2.β Y) ≪≫ (α_ X Y Z.1).symm :=
    Iso.ext (Z.2.monoidal X Y)
  rw [e]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]

/-- The inverse associator on a tensor of three vectors. -/
theorem assoc_inv_tmul (X Y W : C) (x : X.obj) (y : Y.obj) (w : W.obj) :
    linear (α_ X Y W).inv ((tensorEquiv X (Y ⊗ W)).symm
      (x ⊗ₜ[k] (tensorEquiv Y W).symm (y ⊗ₜ[k] w))) =
      (tensorEquiv (X ⊗ Y) W).symm ((tensorEquiv X Y).symm (x ⊗ₜ[k] y) ⊗ₜ[k] w) :=
  congrArg (fun f : (X ⊗ Y) ⊗ W ⟶ (X ⊗ Y) ⊗ W =>
    linear f ((tensorEquiv (X ⊗ Y) W).symm ((tensorEquiv X Y).symm (x ⊗ₜ[k] y) ⊗ₜ[k] w)))
    (α_ X Y W).hom_inv_id

/-- The last part of the hexagon on a vector and a possibly non-pure tensor. -/
private theorem gamma_hexagon_tail (X Y : C) (x : X.obj) (t : (Z.1 ⊗ Y).obj) :
    tensorEquiv Z.1 (X ⊗ Y) (linear ((α_ X Z.1 Y).inv ≫
      (Z.2.β X).inv ▷ Y ≫ (α_ Z.1 X Y).hom)
        ((tensorEquiv X (Z.1 ⊗ Y)).symm (x ⊗ₜ[k] t))) =
    (tensorEquiv X Y).symm.toLinearMap.lTensor Z.1.obj
      (TensorProduct.assoc k Z.1.obj X.obj Y.obj
        ((gamma k H Z X).rTensor Y.obj
          ((TensorProduct.assoc k X.obj Z.1.obj Y.obj).symm
            (x ⊗ₜ[k] tensorEquiv Z.1 Y t)))) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv Z.1 Y).symm.surjective t
  rw [LinearEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | tmul w y =>
    change tensorEquiv Z.1 (X ⊗ Y) (linear ((Z.2.β X).inv ▷ Y ≫ (α_ Z.1 X Y).hom)
      (linear (α_ X Z.1 Y).inv ((tensorEquiv X (Z.1 ⊗ Y)).symm
        (x ⊗ₜ[k] (tensorEquiv Z.1 Y).symm (w ⊗ₜ[k] y))))) = _
    rw [assoc_inv_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
    rfl
  | add t s ht hs => simp only [map_add, TensorProduct.tmul_add, ht, hs]

/-- The vector-space formula for the hexagon of γ. -/
theorem gamma_tensor (X Y : C) (x : X.obj) (y : Y.obj) (z : Z.1.obj) :
    gamma k H Z (X ⊗ Y) ((tensorEquiv X Y).symm (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      (tensorEquiv X Y).symm.toLinearMap.lTensor Z.1.obj
        (TensorProduct.assoc k Z.1.obj X.obj Y.obj
          ((gamma k H Z X).rTensor Y.obj
            ((TensorProduct.assoc k X.obj Z.1.obj Y.obj).symm
              (x ⊗ₜ[k] gamma k H Z Y (y ⊗ₜ[k] z))))) := by
  unfold gamma
  rw [gamma_hexagon]
  exact gamma_hexagon_tail k H Z X Y x (linear (Z.2.β Y).inv
    ((tensorEquiv Y Z.1).symm (y ⊗ₜ[k] z)))

private theorem contract_tensorForm (X Y : C) (φ : Module.Dual k X.obj)
    (ψ : Module.Dual k Y.obj) (t : Z.1.obj ⊗[k] X.obj) (y : Y.obj) :
    finiteRational.contract Z.1.obj (tensorForm U X Y φ ψ)
      ((tensorEquiv X Y).symm.toLinearMap.lTensor Z.1.obj
        (TensorProduct.assoc k Z.1.obj X.obj Y.obj (t ⊗ₜ[k] y))) =
      ψ y • finiteRational.contract Z.1.obj φ t := by
  induction t using TensorProduct.inductionOn with
  | tmul w x =>
    rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, finiteRational.contract_tmul,
      finiteRational.contract_tmul]
    change tensorForm U X Y φ ψ ((Functor.LaxMonoidal.μ U X Y).hom (x ⊗ₜ[k] y)) • w = _
    rw [tensorForm_apply, mul_comm, mul_smul]
    rfl
  | add t s ht hs => simp only [TensorProduct.add_tmul, map_add, ht, hs, smul_add]

/-- Inserting a decomposable covector into the hexagon composes the two operators. -/
theorem contract_gamma_tensor (X Y : C) (φ : Module.Dual k X.obj)
    (ψ : Module.Dual k Y.obj) (x : X.obj) (y : Y.obj) (z : Z.1.obj) :
    finiteRational.contract Z.1.obj (tensorForm U X Y φ ψ)
      (gamma k H Z (X ⊗ Y) ((tensorEquiv X Y).symm (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
    finiteRational.contract Z.1.obj φ
      (gamma k H Z X (x ⊗ₜ[k] finiteRational.contract Z.1.obj ψ (gamma k H Z Y (y ⊗ₜ[k] z)))) := by
  rw [gamma_tensor]
  induction gamma k H Z Y (y ⊗ₜ[k] z) using TensorProduct.inductionOn with
  | tmul w u =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, contract_tensorForm,
      finiteRational.contract_tmul, TensorProduct.tmul_smul, map_smul, map_smul]
  | add t s ht hs => simp only [map_add, TensorProduct.tmul_add, ht, hs]

end CatLib.YetterDrinfeld
