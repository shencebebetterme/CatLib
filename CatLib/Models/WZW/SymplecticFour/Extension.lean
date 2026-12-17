/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:35:24 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Adjoint
public import CatLib.Models.Ising.WittClass
public import CatLib.FusionCategory.Witt.HalfDimension
public import CatLib.FusionCategory.Witt.SpinCharge

/-! # The Witt class of a symplectic extension

Any connected étale algebra on the adjoint branching object has a local
category of dimension four and charge `ζ⁵`. The dimension-four Witt
calculation identifies the class without a choice of equivalence between
the local category and any particular realization of an Ising category.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem S_globalFPDim : fusionGlobalFPDim (C := S) ℂ = globalRoot ^ 2 := by
  apply Complex.ofReal_injective
  rw [← S_positive.categorical_eq_global (fun i => drinfeldIso i.rep),
    S_dimension, Complex.ofReal_pow]

theorem adjointCarrier_half :
    fusionGlobalFPDim (C := S) ℂ = (2 * fusionFPDim ℂ adjointCarrier) ^ 2 := by
  rw [S_globalFPDim, adjointCarrier_fpDim]
  ring

/-- The twist and the regular module suffice to obtain separability. -/
theorem adjointCarrier_etale [MonObj adjointCarrier] [IsCommMonObj adjointCarrier]
    [Simple (RightModules.regular adjointCarrier)] :
    IsConnectedEtaleAlgebraObject ℂ adjointCarrier :=
  S_positive.etale_of_simple_regular adjointCarrier adjointCarrier_connected
    adjointCarrier_twist (by rw [adjointCarrier_fpDim]; exact half_pos globalRoot_pos)

/-- The adjoint extension has the required Witt class whenever the
branching object carries a connected étale algebra. -/
theorem class_eq_ising_of_etale {σ : ℂ ≃+* ℂ} (hs : σ Ising.ζ = Ising.ζ ^ 3)
    [MonObj adjointCarrier] (h : IsConnectedEtaleAlgebraObject ℂ adjointCarrier) :
    classOf ambient = classOf (Ising.model21 σ) := by
  let := SimpleClass.fintype ℂ S
  obtain ⟨Y,t,e,ht,d,hc⟩ := exists_four_of_etale S_nondegenerate S_positive
    adjointCarrier h adjointCarrier_half
  let := SimpleClass.fintype ℂ Y.C
  have eq : multiplicativeCentralCharge t = Ising.ζ ^ 5 := hc.trans S_charge
  have prim : IsPrimitiveRoot (Ising.ζ ^ 5) 16 :=
    Ising.ζ_primitive.pow_of_coprime 5 (by decide)
  have fy := fermionicFour_of_primitive (X := Y) ht eq prim d
  exact e.trans (fy.class_eq ((Ising.model21Data σ hs).fermionicFour (Ising.fermionModel21 σ)))

end CatLib.WZW.SymplecticFour
